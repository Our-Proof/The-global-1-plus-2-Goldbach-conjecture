# 内部复核材料

*English summary.* This folder holds an internal review of the GRH proof that every even N ≥ 4 is a prime plus a prime or a product of two primes. It covers the finite sieve on 42.83 ≤ log N ≤ 4600 (2,020 cells, of which `section-4/` covers the 2,019 cells from log N = 43) and the half-line log N ≥ 4600.
- No fatal error was found, and nothing needs repair.
- All 2,020 cells were replayed with the authors' final verifier, and every margin is positive. The smallest margin is 1.19·10⁻⁵, on [59.3125, 59.375].
- `section-4/runs/001–104` are byte-identical to `replay/001–104` here.
- An implementation written from the manuscript alone, without the authors' code, recomputed all 354 cells with 189 ≤ log N ≤ 4600.
  - Every cell is positive; the smallest margin is 0.0042. This used floating point with outward padding, not interval arithmetic.
  - Taking, for each term, the worse of the two implementations still leaves every cell positive (smallest 2.7·10⁻⁴).
- Not yet recomputed independently: the remainder on [106, 189], and the quadratic-weight range [42.83, 106], which contains the thinnest cell.

The materials below are in Chinese. Nothing in `section-4/` was modified.

## 结论

各方复核都没有发现致命错误，也没有发现需要修补的错误。

| 复核方 | 范围 | 结果 |
|---|---|---|
| 负责人 | 尾部 log N ≥ 4600；有限段主要不等式；外部引用对照原文；用最终代码全量重跑 2,020 格；核对作者回执 | 未发现错误。重跑全部为正，最小余量 1.19·10⁻⁵ |
| V3（逻辑红队） | 有限段附录 fin:1–18，逐条从定义重新推导 | 致命 0、需修补 0、表述级 7 |
| V4（实现审计） | 首格代码与论文逐项对照；不看作者代码，独立重写普通筛一侧；小规模暴力检验 | 未发现影响结论的不一致；普通筛一侧与证书数值吻合 |
| V5（独立重算） | 不看作者代码，只按论文重写对数平均权流程 | [189, 4600] 共 354 格全部独立重算，全部为正，最小 0.0042；[106, 189] 只核了普通筛侧和主项；二次权段未做 |

**重跑与独立重算是两回事。**
- `replay/` 是用作者代码重跑的结果，说明证书可以复现、日志没有误记，也没有漏掉的格子。
- 但如果代码与论文公式不一致，重跑查不出来。这一点要靠不看作者代码的重新实现来检验。

**独立重算目前的覆盖情况**（V4、V5）：

| log N 区间 | 格数 | 独立重算 | 结果 |
|---|---:|---|---|
| [189, 4600] | 354 | 全部分量（V5） | 全部为正，最小 0.0042，在 [228, 230]。<br>作者的下界类量都不大于 V5 的，上界类量 half-upper、main 都不小于 V5 的。<br>每项取两边较差者再相减，仍全部为正，最小 2.7·10⁻⁴ |
| [106, 189] | 370 | 5 个最薄格的普通筛侧和主项（V5） | 与日志同向吻合，日志更保守；余项没有复现。V5 的余项更粗，未实现 fin:11 的权重，在 [133.125, 133.25] 得到负值，这不构成反例 |
| [42.83, 106] | 1,296 | 首格的普通筛侧（V4） | 与证书逐位吻合；其余格子未做，包括全局最薄的 [59.3125, 59.375] |

V5 用的是 float64 加 1e-9 外向放大，不是有向区间算术。余量在 10⁻⁴ 以上时，这足以作为独立核对，但不能替代证书。详见 [V5_indep_REPORT.md](V5_indep_REPORT.md)。

## 与 `section-4/` 的对应

| 本目录 | `section-4/` |
|---|---|
| `replay/000.log`：首格 [42.83, 43]，余量 0.005563912 | 不含（首格属于论文第 2 节） |
| `replay/001.log` – `replay/104.log` | `runs/001.log` – `runs/104.log`，逐字节相同 |
| `first_cell_command.txt` + `section-4/commands.txt` | `commands.txt`（104 行） |
| 复核快照中的验证器源码（哈希见 `snapshot_hashes.txt`） | `verifier/` 下 12 个源文件，与快照相同 |

核对方法和结果见 [receipts_check/RECEIPTS_CHECK.md](receipts_check/RECEIPTS_CHECK.md)。

## 文件

| 路径 | 内容 |
|---|---|
| `REVIEW.md` | 负责人复核报告：尾部逐项核对、有限段核对、外部引用核对、需作者处理的问题 |
| `V3_logic_REPORT.md`、`V4_impl_REPORT.md`、`V5_indep_REPORT.md` | 三席报告 |
| `V5_scripts/` | V5 的独立实现（需 numpy）。`res/NNN.jsonl` 是 [189, 4600] 每格 V5 的值与日志值，`res2/` 是 [106, 189] 薄格的输出，`lead_check.py` 是负责人对这些数据的核对 |
| `replay/` | 用作者最终代码全量重跑的 105 条命令输出（2,020 格），汇总见 `replay/SUMMARY.tsv` |
| `replay_all.py`、`first_cell_command.txt` | 全量重跑脚本，调用 `../section-4/verifier`，并与 `replay/` 逐份比对 |
| `receipts_check/` | 作者回执与 `section-4/` 的核对：脚本、输出、说明 |
| `indep_checks.py` | 独立浮点核对：引理 (30) 的常数，尾部的 M₀、M₁、M₂、E_AP、E_sw，以及 U_N 的下界 |
| `snapshot_hashes.txt` | 复核快照中主要文件的 SHA-256 前缀 |
| `V3_scripts/`、`V4_scripts/` | 两席的检查脚本与日志 |

## 路径对照

各报告写于原工作区，提到的路径与本仓库的对应关系如下：

| 报告中的路径 | 现在的位置 |
|---|---|
| `snapshot/` 下的验证器代码 | `section-4/verifier/` |
| `snapshot/` 下的格子日志 | 旧回执见提交 35a11cd 的 `certificate/`；最终代码日志见 `replay/` 和 `section-4/runs/` |
| `snapshot/paper/`（论文 tex/pdf、`tail/`） | 不在 main 中，见提交 35a11cd |
| `rerun/` | `replay/` |
| `agents/V5_indep_1plus2/` | `V5_scripts/` |
| `lead/src_*`（外部文献源码） | 未收录。可从 arXiv 获取：1709.07609v3（GM）、2312.05628v4（LN）、2207.09452v6（BJS）、2211.08844v1（BS）、2208.01229v3（JS） |

V3、V4 的脚本里写的是原工作区的绝对路径，要在本仓库运行，需要按上表修改路径。

## 复跑

```sh
cd review
python -B replay_all.py 10              # 全部 105 条，10 个并行进程，累计约 6.3 CPU 小时
python -B replay_all.py 2 replay_check 0 95   # 只跑首格和第 95 条，约 1 分钟
python -B receipts_check/cmp_section4.py      # 核对 section-4，只读
python -B indep_checks.py                     # 不到一分钟
python -B V5_scripts/lead_check.py            # 核对 V5 的 354 格数据，只读
```

`replay_all.py` 把输出写到 `review/replay_check/`，不写入 `section-4/`。比对 `replay/` 时，忽略计时行和换行符的差别。
