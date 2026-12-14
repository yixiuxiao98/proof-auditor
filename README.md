# Proof Auditor · 原证明审查 Agent

给定一篇带文字层的数学论文 PDF，审查作者的每一步能否由该处已有的条件推出。程序通过 OpenAI Responses API 调用模型，按 Rethlas 的审查指令阅读和翻译原文。Python 记录页码、行号和依赖，Lean 4.24.0 在本机检查生成的命题、证明和公理。

## 运行第一个示例

按下一节安装依赖后，可在仓库根目录直接重放一个自然数加法证明。示例包含原创的一页 PDF 和手工编写的审查包，无需 API 密钥。

```sh
./proof-audit verify examples/add-zero/note.pdf \
  --review examples/add-zero/review.json --out runs/add-zero
```

打开 `runs/add-zero/report.md`，可看到一项完整通过的证明，点开其中的链接可查看原文位置、Lean 源码与编译日志。这个示例演示从已有译文和证据到 Lean 核验和出报告的流程。要从一篇新论文开始生成审查包，见下文“审自己的论文”。

## 安装依赖

在终端进入同时包含 `proof-audit` 和 `bootstrap.sh` 的目录。首次安装需要联网和磁盘空间来保存 Lean、mathlib 及其编译缓存。自带安装脚本支持 Apple Silicon macOS、x86_64 Linux 和对应的 WSL2 Linux 环境。

先准备 Python 3.8+、Git、curl、tar、zstd 和 Poppler 命令行工具。安装脚本和审查程序优先从 `PATH` 查找每个 Poppler 工具，也能使用本机 Codex 运行环境自带的副本。如需安装，macOS 上可用 `brew install poppler zstd`；Ubuntu 或 WSL2 Ubuntu 上可用 `sudo apt install python3 git curl tar zstd poppler-utils`。随后运行：

```sh
./bootstrap.sh
```

如果已有匹配的固定依赖，可设置 `PROOF_AUDIT_DEPS` 指向同时包含 `toolchain/` 和 `vendor/` 的目录。默认使用项目根目录；如果根目录没有 `toolchain/` 而项目内已有 `.local-deps/`，安装脚本和审查程序都会使用 `.local-deps/`。运行 `./bootstrap.sh --check` 可离线核对环境。若解压软件丢失执行权限，先运行 `chmod +x bootstrap.sh proof-audit`。

## 审自己的论文

在 OpenAI API 平台为要使用的项目[创建 API 密钥](https://platform.openai.com/api-keys)，并在该组织的[账单页面](https://platform.openai.com/settings/organization/billing/overview)确认可用余额。新审查会把相关的论文页图、原文和待复核内容发送到 OpenAI。费用计入密钥所属的 API 组织。

在 Mac 上可以在项目终端运行 `./proof-audit set-key`，按提示粘贴并确认密钥。程序将它保存在 macOS 钥匙串中，以当前项目路径区分。之后在本项目新开的终端会自动使用该密钥。更换密钥或移动项目后，可在当前项目目录再次执行这一命令。

若要为当前终端单独指定密钥，在 zsh 中执行下面三行。已设置的 `OPENAI_API_KEY` 优先于钥匙串。运行 `unset OPENAI_API_KEY` 可恢复使用钥匙串。

```zsh
read -rs 'OPENAI_API_KEY?请粘贴 OpenAI API 密钥并按回车：'
export OPENAI_API_KEY
echo
```

默认模型为 `gpt-6.2-sol`。如需指定其他支持图片、结构化输出和中等推理强度的模型，可在启动前设置 `export PROOF_AUDIT_MODEL=gpt-6.2-astra`。准备好后运行：

```sh
./proof-audit verify "/路径/论文.pdf" --fresh --out runs/my-paper
```

第一次使用一个全新的输出目录。中断后用相同命令和目录续跑。程序可复用旧版 Codex CLI 留下的、已通过校验的调用记录，新 API 调用按模型单独缓存。不同论文使用不同目录。扫描版 PDF 需要先有可定位的文字层。离线重放已有审查包时，使用 `--review 审查包.json` 和独立的输出目录，此模式无需密钥。对某个条目及其依赖单独核查可用 `--only 条目ID`。`--fresh` 和显式使用的 `--feedback` 在需要新的模型结果时会调用 API。

加上 `--fresh --keep-going` 后，程序会同时准备最多三个条目。若某条目的草稿或复核多次失败，程序会记录原文位置和失败原因，继续审查其余条目。部分审查包保存在 `partial-generation.json`，双语报告会标明未处理的条目及其影响的依赖。正文中可定位的外部文献引用会保留为待核依据。

## 流式运行与离线重放

Drappeau–Maynard 论文的审查在续跑时使用了 `stream_audit.py`。这个可选入口需要 Python 3.9+。它从同一目录加载 `proof-audit`，使用 Responses API 的服务器发送事件（SSE）接收模型回复。以下命令使用该次续跑的传输方式：

```sh
python3 stream_audit.py --probe-first verify "inputs/paper.pdf" --fresh --keep-going --out runs/my-paper
```

`--probe-first` 先执行一个尚未缓存的请求。它核验完整回执和所需 JSON 结构，成功后才放行其他并发请求。若中断，保留输出目录并重复同一命令。命令示例可用于自己的论文；独立生成的翻译、证明草稿和判定可能有差异。

如有已保存的 `review.json` 和对应的原始 PDF，可在另一个目录离线重放，无需 API 密钥：

```sh
./proof-audit verify "inputs/paper.pdf" --review "reviews/review.json" --out runs/replay
```

## 阅读结果

打开输出目录的 `report.md`。完整报告会列出全文登记数、尝试数、完整通过数、部分通过数和未处理数，并链接到原文位置、Lean 目标、源码和日志。

同一篇论文可以在同一输出目录中分别核查不同条目。`--only` 将本次核查限定为所选条目和它依赖的前置结果。每种选择及全文审查的详细报告、断点分别保存在 `checks/` 下，输出目录顶层的 `report.md` 指向最近完成的一次核查。

主报告 `report.md` 和逐页登记 `page-register.md` 都在同一条结果旁对照显示中文和英文。新审查的步骤说明、判定理由和未决原因也使用两种语言。例如，“本次未能判定 / Undetermined”表示尚未证实或证伪该步，“原文范围内已证伪 / Refuted under the original assumptions”表示反证已经通过核查并适用于原文条件。逐项保存的 `checkpoint.json` 和最终的 `results.json` 同时保留状态码 `status` 和双语名称 `status_label`。

论文引文、Lean 源码和编译器日志保留原文。离线重放旧审查包时，程序用双语呈现判定和新生成的诊断，旧包中已有的自由文字批注保留原语言。

如果一个主张在某一行的中途结束，步骤报告只引用截至该处的原文。旧包若缺少按该边界复核的记录，受影响的依据会标为待核；可在新输出目录用 `--fresh` 从原文重新审查。

- `page-register.md` 与 `source-evidence.json` 给出原文摘录和当处可用依据，后文补充单独记录。
- 一次 Lean 编译失败只产生诊断。已证反例、原文依据不足和形式化未完成分别报告。含 `sorry` 或自设公理的结果不能计作通过。
- 上游 Rethlas 的额外报告校验器需要 Python 包 `requests` 与 `jsonschema`。如需启用，可在自己的虚拟环境安装二者并设置 `RETHLAS_PYTHON` 指向该环境的 Python。结果见 `rethlas-validation.json`。
- 新论文若需额外 mathlib 模块，可在本次安装的 `vendor/mathlib` 内使用同一版本的 `lake exe cache get 模块名`。

## 通用测试

准备好上述依赖后，在项目目录运行以下命令。

```sh
python3 -m unittest -v test_audit
```

Python 3.9+ 可再运行传输层测试。它使用本地模拟的 HTTP 回复和虚构凭据。

```sh
python3 -m unittest -v test_stream_audit
```

`reviews/` 可保存按原件哈希命名的审查包。依赖版本锁定为 [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0)、[mathlib](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) 和 [Rethlas](https://github.com/frenzymath/Rethlas/tree/e7e48a6d30e7f0ddf0ed1909a594a1f0cfe2c2b7)。
