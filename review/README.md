# 内部复核材料

*English summary.* This folder holds an internal review of the GRH proof that every even N ≥ 4 is a prime plus a prime or a product of two primes. It covers the finite sieve on 42.83 ≤ log N ≤ 4600 (2,020 cells, of which `section-4/` covers the 2,019 cells from log N = 43) and the half-line log N ≥ 4600.
- No fatal error was found, and nothing needs repair.
- All 2,020 cells were replayed with the authors' final verifier, and every margin is positive. The smallest margin is 1.19·10⁻⁵, on [59.3125, 59.375].
- `section-4/runs/001–104` are byte-identical to `replay/001–104` here.
- A recomputation of selected cells that does not use the authors' code is in progress.

The materials below are in Chinese. Nothing in `section-4/` was modified.

## 结论

三方复核都没有发现致命错误，也没有发现需要修补的错误。

| 复核方 | 范围 | 结果 |
|---|---|---|
| 负责人 | 尾部 log N ≥ 4600；有限段主要不等式；外部引用对照原文；用最终代码全量重跑 2,020 格；核对作者回执 | 未发现错误。重跑全部为正，最小余量 1.19·10⁻⁵ |
| V3（逻辑红队） | 有限段附录 fin:1–18，逐条从定义重新推导 | 致命 0、需修补 0、表述级 7 |
| V4（实现审计） | 首格代码与论文逐项对照；不看作者代码，独立重写普通筛一侧；小规模暴力检验 | 未发现影响结论的不一致；普通筛一侧与证书数值吻合 |
| V5（独立重算） | 不看作者代码，只按论文重写对数平均权流程，抽样重算各段最薄的格子 | **进行中**，完成后补入本目录 |

**重跑与独立重算是两回事。**
- `replay/` 是用作者代码重跑的结果，说明证书可以复现、日志没有误记，也没有漏掉的格子。
- 但如果代码与论文公式不一致，重跑查不出来。这一点要靠不看作者代码的重新实现来检验。目前只有首格的普通筛一侧（V4）做过。转换项余项的代码还没有人独立重写过。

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
| `V3_logic_REPORT.md`、`V4_impl_REPORT.md` | 两席报告 |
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
| `lead/src_*`（外部文献源码） | 未收录。可从 arXiv 获取：1709.07609v3（GM）、2312.05628v4（LN）、2207.09452v6（BJS）、2211.08844v1（BS）、2208.01229v3（JS） |

V3、V4 的脚本里写的是原工作区的绝对路径，要在本仓库运行，需要按上表修改路径。

## 复跑

```sh
cd review
python -B replay_all.py 10              # 全部 105 条，10 个并行进程，累计约 6.3 CPU 小时
python -B replay_all.py 2 replay_check 0 95   # 只跑首格和第 95 条，约 1 分钟
python -B receipts_check/cmp_section4.py      # 核对 section-4，只读
python -B indep_checks.py                     # 不到一分钟
```

`replay_all.py` 把输出写到 `review/replay_check/`，不写入 `section-4/`。比对 `replay/` 时，忽略计时行和换行符的差别。
