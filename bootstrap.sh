#!/usr/bin/env bash
# 安装固定版本的 Lean、Rethlas、mathlib，并下载所需模块的编译缓存。
set -euo pipefail
package_dir=$(cd "$(dirname "$0")" && pwd)
default_deps=$package_dir
if [[ -d "$package_dir/.local-deps" && ! -d "$package_dir/toolchain" ]]; then
    default_deps="$package_dir/.local-deps"
fi
version=4.24.0
mathlib_rev=f897ebcf72cd16f89ab4577d0c826cd14afaafc7
rethlas_rev=e7e48a6d30e7f0ddf0ed1909a594a1f0cfe2c2b7
mode=${1:-install}
if [[ $# -gt 1 || ( "$mode" != install && "$mode" != --check ) ]]; then
    echo "用法：./bootstrap.sh [--check]" >&2
    exit 2
fi
need() {
    local executable
    executable=$(type -P "$1") && [[ -f "$executable" && -x "$executable" ]] || {
        echo "缺少 $1，请先安装并加入 PATH。" >&2
        exit 1
    }
}
for tool in python3 git; do need "$tool"; done
python3 -c 'import sys; sys.exit("需要 Python 3.8 或更新版本") if sys.version_info < (3, 8) else None'
# Resolve a relative dependency override from the calling directory, as proof-audit does.
install_dir=$(python3 -c 'from pathlib import Path; import sys; print(Path(sys.argv[1]).expanduser().resolve())' "${PROOF_AUDIT_DEPS-$default_deps}")
case "$(uname -s)-$(uname -m)" in
    Linux-x86_64)
        platform=linux
        lean_sha=b14f5e5159219dd1a1956c3b806813319f5e94ccd5bdfd56f54520609a5bb5ec
        ;;
    Darwin-arm64|Darwin-x86_64)
        if [[ "$(uname -m)" != arm64 && "$(sysctl -in hw.optional.arm64 2>/dev/null || true)" != 1 ]]; then
            echo '本安装脚本的 macOS 工具链适用于 Apple Silicon。' >&2
            exit 1
        fi
        platform=darwin_aarch64
        lean_sha=17ee554702c199fc03f37b1c3708245671c93f5d932dcff55a03fa6cdb5e5adf
        ;;
    *) echo '本安装脚本支持 Apple Silicon macOS 和 x86_64 Linux（含 WSL2）。' >&2; exit 1 ;;
esac
lean_name="lean-$version-$platform"
lean_dir="$install_dir/toolchain/$lean_name"
vendor_dir="$install_dir/vendor"
# Search the application PATH first and the Codex-bundled Poppler last.
bundled_poppler=~/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/poppler/poppler/bin
node_bin=~/nodejs-v24/bin
for tool in pdftotext pdfinfo pdftoppm; do
    PATH="$lean_dir/bin:$node_bin:$PATH:$bundled_poppler" need "$tool"
done
modules=(
    Mathlib.Analysis.SpecialFunctions.Pow.Real
    Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
    Mathlib.Data.Int.Interval Mathlib.Data.Int.ModEq
    Mathlib.Data.Nat.Factorization.Basic Mathlib.Data.Nat.Factorization.Defs
    Mathlib.Data.Nat.Factorization.Induction Mathlib.Data.Real.Sqrt Mathlib.Data.ZMod.Basic
    Mathlib.Logic.Equiv.Prod Mathlib.SetTheory.Cardinal.Finite
    Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
)
check_repo() {
    local path=$1 rev=$2
    [[ "$(git -C "$path" rev-parse HEAD)" == "$rev" ]] || {
        echo "$path 的提交与固定版本不符。" >&2; exit 1;
    }
}
install_repo() {
    local name=$1 url=$2 rev=$3 target="$vendor_dir/$1"
    if [[ ! -e "$target" ]]; then
        git init -q "$work_dir/$name"
        git -C "$work_dir/$name" remote add origin "$url"
        git -C "$work_dir/$name" fetch --depth 1 origin "$rev"
        git -C "$work_dir/$name" checkout -q --detach FETCH_HEAD
        mv "$work_dir/$name" "$target"
    fi
    check_repo "$target" "$rev"
}
if [[ "$mode" == install ]]; then
    mkdir -p "$install_dir/toolchain" "$vendor_dir"
    work_dir=$(mktemp -d "$install_dir/.proof-audit-install.XXXXXXXX")
    trap 'rm -rf -- "$work_dir"' EXIT
    if [[ ! -x "$lean_dir/bin/lean" ]]; then
        [[ ! -e "$lean_dir" ]] || { echo "$lean_dir 已存在且不完整，请选择新的依赖目录。" >&2; exit 1; }
        for tool in curl tar zstd; do need "$tool"; done
        curl -fL --retry 3 "https://releases.lean-lang.org/lean4/v$version/$lean_name.tar.zst" -o "$work_dir/lean.tar.zst"
        python3 - "$work_dir/lean.tar.zst" "$lean_sha" <<'PY'
import hashlib, sys
digest = hashlib.sha256()
with open(sys.argv[1], "rb") as archive:
    for block in iter(lambda: archive.read(1048576), b""):
        digest.update(block)
if digest.hexdigest() != sys.argv[2]:
    raise SystemExit("Lean 安装包 SHA-256 不匹配")
PY
        zstd -dc "$work_dir/lean.tar.zst" | tar -xf - -C "$work_dir"
        mv "$work_dir/$lean_name" "$lean_dir"
    fi
    install_repo Rethlas https://github.com/frenzymath/Rethlas.git "$rethlas_rev"
    install_repo mathlib https://github.com/leanprover-community/mathlib4.git "$mathlib_rev"
fi
[[ -x "$lean_dir/bin/lean" && -x "$lean_dir/bin/lake" ]] || { echo '缺少 Lean 或 Lake，请运行 ./bootstrap.sh。' >&2; exit 1; }
export PATH="$lean_dir/bin:$PATH"
lean_info=$(lean --version)
[[ "$lean_info" == *"version $version,"* ]] || { echo "$lean_info" >&2; exit 1; }
check_repo "$vendor_dir/Rethlas" "$rethlas_rev"
check_repo "$vendor_dir/mathlib" "$mathlib_rev"
missing_modules() {
    local module module_path
    for module in "${modules[@]}"; do
        module_path=$(printf '%s' "$module" | tr '.' '/')
        [[ -f "$vendor_dir/mathlib/.lake/build/lib/lean/$module_path.olean" ]] || printf '%s\n' "$module"
    done
    return 0
}
missing=$(missing_modules)
if [[ -n "$missing" && "$mode" == install ]]; then
    (cd "$vendor_dir/mathlib" && lake exe cache get "${modules[@]}")
    missing=$(missing_modules)
fi
if [[ -n "$missing" ]]; then
    echo "缺少已编译的 mathlib 模块，请运行 ./bootstrap.sh：" >&2
    echo "$missing" >&2
    exit 1
fi
echo "$lean_info"
echo '固定版 Rethlas、mathlib 和所需模块已就绪。'
