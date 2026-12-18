# 研究成果收录规范 · Publishing research results

`main` 只收录已有实质结论、可以检查证据的研究。只有失败尝试或未验证猜想的工作留在研究分支。已证明的反例、精确值、严格界或可复核的改进都可以独立收录。明确区分可行解、最优性证明和开放问题。手稿标明 AI 的参与方式，分别记录人工复核和同行评审状态。自动检查通过不计作人工复核。

1. 从最新的 `main` 建立独立研究分支。每个项目使用独立目录，说明前人工作、输入、适用条件、结论、限制与复现命令。
2. 中英文标题写出领域、问题、关键限制和具体结果。采用文献中常见的术语、作者名、猜想编号和参数。缩写、同义词和其他语言的常用译名放入关键词。同步论文、PDF 元数据和项目概览。
3. 在 [catalog.json](catalog.json) 添加项目。每篇论文首页只占一行，精选中英文关键词放入 index_keywords。按可独立引用的结论分条，使用永久不变的小写英文 ID。复用学科标签，允许一条结论跨多个学科。记录原文定理号和仓库根目录相对路径，区分数学证明、Lean 验证范围、有限实验与同行评审状态。
4. 运行项目复核命令，再运行下列命令。首页标记下方的内容由目录生成。将目录、首页与证据一同提交，核对分支差异后再合入。

```sh
python3 search.py --build
python3 search.py --check
python3 search.py --json
```

## Machine access

```sh
python3 search.py --help
python3 search.py --field graph-theory 群测
python3 search.py --json "Conjecture 4.4"
```

Read [catalog.json](catalog.json) directly. Each project provides the shared model, status, keywords and links for its results. Each result has a stable ID, bilingual title and claim, field IDs, keywords and evidence. Resolve repository-relative file paths against `base_url`. Look up a result by stable ID with `python3 search.py --json gt-sparse`.

Local search matches all supplied terms within one result, its disciplines, project ID and shared keywords. Quote a phrase to keep its words together. Use `--field` for exact discipline membership and `--json` for structured output. An empty query lists the full catalog. Only supported findings belong on `main`. Keep unsuccessful experiments on research branches.
