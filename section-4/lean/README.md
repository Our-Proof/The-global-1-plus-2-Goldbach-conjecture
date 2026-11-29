# 第 4 节的 Lean 核验

从仓库根目录运行下列命令。先按[原项目说明](../../section-2-3-lean/README.md)准备 Lean 4.35.0 和锁定的 Mathlib。也可以把已准备好的同一版本的 Lake 环境目录作为脚本的唯一参数。

```sh
section-4/lean/check.sh
```

脚本在临时目录里编译模块。要单独核对表格是否与原始记录逐行一致，可以运行 `python3 -B section-4/lean/export_rows.py --check`。数值算法、原始日志审计和重新计算指定区间的命令见[第 4 节说明](../README.md)。

| 文件 | 核验内容 |
|---|---|
| [SectionFourRows](SectionFourRows.lean) · [CellTransfer](CellTransfer.lean) | 2,019 个闭区间覆盖实数范围 $43\leq\log N\leq4600$。每条记录的普通筛预算减去同一方案的三项扣除，至少余下 0.000011896 个归一化单位。生成表保留原始运行号和方案所在行号。 |
| [CellNormalization](CellNormalization.lean) | 从记录的截断参数证明 $N<zy^3$，并证明实际归一化因子 $X V_N(z)$ 为正。三角权使用 $X=N/2$，二次权使用 $X=N/6$。 |
| [MiddleSwitch](../../section-2-3-lean/ChenSections/MiddleSwitch.lean) · [CellSieveAssembly](CellSieveAssembly.lean) | 把公式（3）的整除和化为逐项权重。对包含三个不同素因子的余项，按中等大小素因子的数目扣除全权或半权。普通筛下界和换筛上界同时成立时，推出论文定义的表示数为正。 |
| [MiddleOrdinary](../../section-2-3-lean/ChenSections/MiddleOrdinary.lean) · [CellOrdinaryDeletion](CellOrdinaryDeletion.lean) | 从 von Mangoldt 加权和删去真素数幂及补数为 1 的项。总损失至多为 $M(\lfloor\sqrt N\rfloor+1)\log N$，三角权取 $M=1$，二次权取 $M=1/4$。 |
| [BetaZero](BetaZero.lean) · [OrdinaryProgression](OrdinaryProgression.lean) | 证明二次权的一种零点误差函数在非负对数模数上单调，并把两种权函数的逐点算术级数误差转为整个区间的归一化上界。使用这些定理需要提供相应逐点估计，并证明打印的体积下界不超过实际的全奇素数乘积。 |
| [WeakestCellVolume](WeakestCellVolume.lean) | 用有理数精确计算 250 以内奇素数的乘积，证明余量最小的记录满足上述体积下界。同一界还适用于另 173 条记录。 |

[全范围拼接定理](../../section-2-3-lean/ChenSections/RangeAssembly.lean)采用有限范围内的二元哥德巴赫验算和论文第 2、3 节的命题。要得到全范围 1+2 的 Lean 证明，仍需向[中段定理](CellOrdinaryDeletion.lean)提供实际普通筛和的下界及换筛三素因子和的上界，并接入有限验算。正余量证明的是这两条估计足以推出存在性。所得表示允许第二项为素数或两个不同素数的乘积。
