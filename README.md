# Q3.2：泊松镜段的逃逸

研究证明稿，v1.1，2026 年 11 月 25 日。

[阅读论文 PDF](Q3_2_proof.pdf) · [LaTeX 主文件](Q3_2_proof.tex)

本仓库收录论文及编译所需源码。数学陈述和证明以论文为准。

## 编译

需要 XeLaTeX、latexmk，以及字体 Noto Serif CJK SC、Noto Sans CJK SC。

```sh
mkdir -p build
latexmk -xelatex -interaction=nonstopmode -halt-on-error -outdir=build Q3_2_proof.tex
```

编译结果位于 `build/Q3_2_proof.pdf`。仓库根目录的 PDF 保留原始交付版本。

## Lean 源码与验证记录

[Lean 工程说明](lean/README.md)包含验证入口、工具链和验收范围。源码、依赖锁及原包验证记录保存在 `lean/`。此处收录所提供的已验证源码包；上传时核对了 SHA256 清单，未在本机重新编译。
