# 第 4 节区间记录的 Lean 核验

这份补充核验对应 Our-Proof 提交 `d5de7d8279fa276736c7413eae9557bd59670378` 的 104 份计算记录。每个闭区间选取同一个筛参数方案的四项数据，即普通筛预算与三项扣除量。区间端点以 1/256 为单位，预算和扣除量以归一化筛权的十亿分之一为单位。[上游第 4 节](https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture/tree/d5de7d8279fa276736c7413eae9557bd59670378/section-4)

`SectionFour.sectionFourCoverage` 证明，对从 43 到 4600 的每个长度为 1/256 的基本闭区间，表中均有一条记录覆盖它。这条记录的预算至少比三项扣除量之和多 11,896 个单位。证明也核对该方案打印的净值与四项有向舍入结果相容。相邻区间共用端点，覆盖包括最右端点 4600。

`CellCertificate.lean` 给出区间、算术条件与覆盖定理。`export_rows.py` 从原始计算记录提取数据，生成 `SectionFourRows.lean`。Lean 内核检查生成表的覆盖与算术。数据来源仍是项目的计算记录。要据此推出每个偶数都有陈氏表示，还需证明这些记录中的预算和扣除量确实界定各区间的数学筛和。

从本目录运行以下命令。Lean 文件只依赖标准库。中间编译产物放在临时目录。

```sh
python3 -B export_rows.py
python3 -B ../verify.py
build_dir=$(mktemp -d)
lean +leanprover/lean4:v4.35.0 -o "$build_dir/CellCertificate.olean" CellCertificate.lean
LEAN_PATH="$build_dir" lean +leanprover/lean4:v4.35.0 SectionFourRows.lean
```

本地的 `verify.py` 还会逐行检查打印精度。预算向下舍入、三项扣除量向上舍入、净值向下舍入时，同一方案的净值与四项重算净值的差必在零至四个末位单位之间，包含零、不含四。原始 10,675 条参数方案记录均满足此界。
