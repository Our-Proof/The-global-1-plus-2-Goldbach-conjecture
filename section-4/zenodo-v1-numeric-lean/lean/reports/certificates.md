# Section 4：独立数值证书提取、校验与复算

完成日期：2026-12-04（Asia/Shanghai）。本报告只覆盖分配给数值证书工作的文件；没有修改其他 agent 的 Lean 定义或证明。

## 1. 结论与证据边界

已独立提取并校验 **104 条命令、104 份运行记录、2019 个连续闭区间、10675 条候选 option**。精确覆盖 `[43, 4600]`，每个 cell 选择四项差值 `budget - main - remainder - endpoint` 最大的一行，而且选中差值严格为正。保留所有负值/未选中的候选，不将它们删除后冒充完整记录。

**这是既有记录中 printed bounds 的数值证书，不是产生这些界的分析估计本身的证明。** Python 提取、Python 官方复算、Lean 内核证明是不同证据层。本子任务生成的 `Section4/CertificateData.lean` 只含数据声明，不含 theorem、structure、axiom 或证明占位符；本报告不把 Python 成功运行说成 Lean 内核已经验证。通用 `Cell`、`checkChain` 与 `by decide` 证明由主代理在其他文件负责。

## 2. 固定来源与 SHA256 硬校验

- 固定仓库 revision：`d5de7d8279fa276736c7413eae9557bd59670378`。
- 原始本机目录：`/Users/joshua/Documents/Codex/2026-12-04/https-zenodo-org-records-24603388-https/work/upstream/section-4`。
- 实际计算只读来源：`/data1/home/zhuty/section4_zenodo_24603388_20261204/source/section-4`（.3）。
- 提取器内嵌 **121 个源文件的逐文件 SHA256**，包括全部运行日志、commands、verify、verifier 模块和 Section 4 文档。
- 初次建立 pins 时，另将每个文件的 Git blob SHA1 对照已有固定 commit 的完整 tree 元数据逐项检查。该源码分发目录不是 `.git` checkout；没有把 `git rev-parse` 失败冒充验证通过。
- 每次提取或 `--check` 都重新检查完整文件集合、逐文件 SHA256 与聚合摘要；不提供跳过来源验证的 CLI 开关。缺失、多余、变更或符号链接源文件均拒绝。
- 聚合方式：按相对路径排序，对 UTF-8 字符串 `sha256 + 两个空格 + 相对路径 + LF` 拼接后求 SHA256。
- 聚合 SHA256：

```text
e51d275b791172633fa7fb9f477331c4355d2f0963c13a7795f71dc5fdef5a2a
```

全部逐文件摘要同时保存在 `certificates.json` 的 `source_sha256` 中。这里只固定和核对收到的来源；并不声称 SHA256 自身证明作者身份或数学真伪。

## 3. 精确端点与整数网格

端点只从 `commands.txt` 的 `--cover` 和 `--width` 以 `fractions.Fraction` 构造：从左端点累加 width，最后一段取 `min(left + width, end)`。日志中的三位小数仅用于一致性检查，从不充当区间真实端点。

- 实际约分后的端点分母集合：`{1, 2, 4, 8, 16, 32, 64, 128, 256}`。
- 自动计算出的最小公倍数：**256**。
- `endpointScale : Nat := 256`。
- **1000 不可用**：例如 `15185/256 × 1000` 不是整数，使用它会损失真实区间。
- 所有九位小数的数值字段由十进制字符串直接转 Fraction，再精确映射到整数；固定 `valueScale : Nat := 1000000000`。
- 没有从 float 解析或计算任何证明数据；连辅助端点标签也使用精确整数的 nearest/ties-to-even 格式化。

额外硬验证：命令/记录一一对应、命令回显、选项顺序与完整数量、mixed levels、每个 cell 左右次序、全局相邻端点相等、起终点、PASS 汇总、elapsed 标签与 `exit 0` 均一致。验证用显式异常而非可被 `python -O` 消除的 assert。

## 4. 选项保留与选择规则

`certificates.json` 按 run 保存原始 command、完整 argv、全部命令参数、精确起终点/width、记录文件名与 PASS 汇总。每个 cell 保存：

- 约分后的精确左右端点、统一网格上的 lo/hi、源行号和完整 header；
- 所有 option 的原始行、源行号、theta、cutoff、extra fields、原始九位小数文本与整数值；
- 从四个打印界重新算出的精确 margin，选中 option 的 **零基索引**，以及独立保存的 reported net。

共有 **302** 条 `theta=mixed` option，其中 **297** 个 cell 最终选中 mixed。未选中的负 margin 仍保留；只有整个 cell 缺乏正的最强四项差值时才拒绝。

选择只依据 `budget - main - remainder - endpoint`，不是依据 printed `net`。同分时固定选择原记录顺序中的第一行，保证确定性。另检查选中行的 reported net 为正及每个 run 的 reported-net PASS 汇总；这些检查不将 reported net 冒充四项证书。

## 5. 交接给 Lean 的数据 API

使用主代理确认的 API：

```lean
import Section4.Certificate

namespace Section4

def endpointScale : Nat := 256
def valueScale : Nat := 1000000000
-- paperCellsRun001, ..., paperCellsRun104 : List Cell
-- Cell 构造字段顺序：lo, hi, ordinary, principal, character, endpoint
-- ordinary/budget, principal/main, character/remainder, endpoint 均为 Int。
def paperCells : List Cell := List.flatten [ ... ]

end Section4
```

实际交付文件包含 104 个 run 列表和完整 2019 行数据，不含上面示意中的省略号。只实例化现成 `Cell`；没有另定义同名结构。每一行是 `⟨lo, hi, B, M, R, E⟩`，所有数值是整数。

预期由主代理另外证明：

```lean
checkChain paperCells (43 * endpointScale) (4600 * endpointScale) = true
```

本数据生成任务没有运行或引入 `native_decide`，也没有引入公理或占位证明。

## 6. 最弱 cell 的可手算见证

- 全局第 **119** 个 cell，run **009** 的第 **1** 个 cell。
- 精确区间：`[949/16, 15185/256]`；统一网格 `[15184, 15185]`。
- 打印标签：`[59.312,59.316]`，不是精确端点。
- 选中 option 索引 **12**（零基），源记录第 **15** 行，`theta=mixed`。
- `levels=0.3880,0.3680,0.3500`，`cutoff=7.6250,7.1250,6.8750`。

```text
ordinary / budget    = 175283320 / 1000000000
principal / main     = 166386680 / 1000000000
character / remainder=   8884743 / 1000000000
endpoint             =         1 / 1000000000

175283320 - 166386680 - 8884743 - 1 = 11896 > 0
11896 / 1000000000 = 1487 / 125000000 = 0.000011896
```

全局最小 reported-best-net 是 **0.000011898**。与四项差值相差 `2/10^9`，不得混淆为同一数字。官方审计与独立 Fraction 提取均得到上述最小值与区间。

## 7. 实际官方复算

主机：`ZhangLabCQMU-3` / `172.16.47.3`；Python **3.13.9**；标准库；断言启用；所有官方任务串行、`nice -n 10`。设置 `OMP_NUM_THREADS=1`、`OPENBLAS_NUM_THREADS=1`、`MKL_NUM_THREADS=1`、`NUMEXPR_NUM_THREADS=1`。未使用随机数，也未设置没有意义的随机种子。

| 官方命令 | 实测 wall time | 峰值 RSS（KiB） | 结果 |
|---|---:|---:|---|
| `python -B verify.py` | 0.08 s | 12288 | exit 0；104 runs / 2019 cells / 精确覆盖及正值检查通过 |
| `python -B verifier/check_primitive.py` | 0.97 s | 18432 | exit 0；十组有限原语检查通过 |
| `python -B verify.py --replay 95` | 35.85 s | 77612 | exit 0；run 095 的 8 个 cell、非计时打印行与原记录一致 |

官方执行窗口为 **2026-12-04 08:40:16–08:40:53 +08:00**。这里只重放 095，**没有启动 all 重放**。官方 replay 包装器按源码启动一个计算子进程，父进程等待；同一时刻只有一个活跃的数值计算任务，没有并行重放或多核铺开。日志中的约 99–100% CPU 是单逻辑核的利用率，不是吃满整台服务器。

原语检查日志包括 1250 gaps / 15 mean squares、398 Rosser coefficients、768 primitive moments、22272 transferred-band cases、1494 rational triples 等有限样例。**有限样例通过不等于所有分析原语的形式化普遍证明。**

真实原始日志在 `verification/records-audit.log`、`verification/primitive.log`、`verification/replay-095.log`，包括命令、时间戳、环境、资源用量与 exit code。

## 8. 独立测试及反篡改

`test_extract_certificates.py` 共 **29 个测试全部通过**，耗时 **4.648 s**。提取器 `--check` 对现有 JSON 与 Lean 声明重新逐项/逐字比对通过。执行窗口为 **2026-12-04 08:42:06–08:42:12 +08:00**，记录在 `records-audit.log` 的独立测试区段。

明确覆盖：

- 修改端点标签拒绝；修改 JSON 的精确端点拒绝；修改源日志后 SHA256 拒绝；
- 四项 margin 为负/为零，即使 printed net 为正，仍拒绝；
- 空 option、漏一个 option、mixed levels 错误拒绝；
- 负成本、非九位精度、命令回显、汇总、退出状态或尾部记录异常拒绝；
- 非正 width、重复命令选项、空 theta 拒绝；
- JSON 浮点数、NaN/Infinity、重复键、bool 替代 integer 均拒绝；
- 用特制精确小例子检查最大四项 margin 不等于最大 printed net 时仍正确选取，并固定同分顺序；
- 所有 10675 个差值都用 Fraction 再算，所有 2019 行 Lean 数字都与选中 JSON 行一致；
- 有意保留未选中的负值，确认 mixed 原始信息没有丢失。

变异测试只写临时副本，原始来源只读。没有运行 upstream 数值模块来充当“独立提取”。

## 9. 可重复运行

下面路径是已验证的远程 .3 路径；无需第三方 Python 包。

```sh
BASE=/data1/home/zhuty/section4_zenodo_24603388_20261204
cd "$BASE/numeric-certificates"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export SECTION4_SOURCE="$BASE/source/section-4"

nice -n 10 python -B scripts/extract_certificates.py \
  --source "$SECTION4_SOURCE" --json certificates.json \
  --lean Section4/CertificateData.lean --check
nice -n 10 python -B scripts/test_extract_certificates.py
```

要重新生成 JSON 与 Lean 数据声明，去掉 `--check`；不要将输出路径指向只读源码树，提取器也会阻止这样做。输出不包含时间戳或执行机绝对路径，因此固定来源产生确定内容。

## 10. 交付摘要

| 文件 | SHA256 |
|---|---|
| `scripts/extract_certificates.py` | `6be6f17046cad9d64711925b8935875aec4854b431f08ee9b44391129fa44233` |
| `scripts/test_extract_certificates.py` | `b114da385f9e9616e987c53e89381b0aaa86f211c5b9b2ce3c23015179d4a7c0` |
| `certificates.json` | `1b03b5608112f2114d1698a5d8228c76884008427c6639971659e531db45b7fa` |
| `Section4/CertificateData.lean` | `109887139f4e5b572427cb1311c4ed0ca486bd0cf8a9c3234db1f93988a4201e` |

完整交付另含本报告和三份 verification 日志。没有修改其他 agent 的文件。
