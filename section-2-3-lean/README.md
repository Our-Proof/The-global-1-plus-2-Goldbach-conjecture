# 《The global 1+2 Goldbach conjecture》第2、3节的Lean形式化

形式化固定Overleaf提交`4bd2d5e98da81f4f1af288e0dd508aaaca287f93`。第2、3节与交付前同步的提交`e55146412a1856933f8864763893ca294c4efbc8`在正文和共用解析文件中逐字一致。第2节的命题见`first-cell-proof.tex`开头，第3节的命题见`tail-proof.tex`第17行。第2节是偶数\(N\)在\(42.83\le\log N\le43\)时的加权下界。第3节是偶数\(N\)在\(\log N\ge4600\)时的表示数下界。[Overleaf项目](https://www.overleaf.com/project/6b092a0cf0ba60518d5fbaac)

## 定理入口

| 论文命题 | Lean定理 | 结论 |
| --- | --- | --- |
| 第2节`prop:first-paper` | `ChenSections.section_two_under_grh` | 指定范围内的加权和严格大于\(0.008(N/6)V_N(z)\)。 |
| 第3节`prop:tail` | `ChenSections.section_three_under_grh` | 全部指定偶数满足\(C(N)>0.0059U_NN/(\log N)^2\)。 |

[Manuscript.lean](ChenSections/Manuscript.lean)给出两条命题与计数定义。计数在自然数的有限素数集合中进行，要求\(N-p\ge2\)、平方自由、至多含两个素因子。第2节的加权和还要求\((p,N)=1\)。

[Final.lean](ChenSections/Final.lean)显式接受[GRHHypotheses.lean](ChenSections/GRHHypotheses.lean)中定义的临界线条件。[CheckedUpstream.lean](ChenSections/CheckedUpstream.lean)将论文所引固定版本的RH与本原Dirichlet零点定理传给同一证明，导出无参数的`ChenSections.section_two`和`ChenSections.section_three`。[独立核验](https://math.mit.edu/~drew/shortgrh/)

## 证明与正文的对应

- 第2节普通筛从实际素数补数和带权容斥开始，核验22行普通筛与1378个有向分块。主特征由ζ积分误差控制，本原非主特征由真实Weil显式公式与实轴Poisson质量控制。[普通筛入口](ChenSections/LowerOrdinaryProofComplete.lean)
- 第2节换筛将两个真实素数长窗从三元组中分离，核验主项、短窗均方、631个非平凡导子的矩及端点费用。非主特征长窗使用Poisson零点质量、分段窗的傅里叶估计和素数幂删除。[换筛入口](ChenSections/LowerSwitchedProofComplete.lean)
- 第3节从实际陈氏筛不等式出发，证明任意维Rosser权的支持和主项质量，落实Mertens乘积、算术级数误差及真实矩形的带权乘法大筛。两个本原特征的素数分布范围经闭端去平滑及Abel分部求和得到。[上端入口](ChenSections/UpperBranchComplete.lean)

第3节的Lean证明使用普通筛费用\(0.0402\)和换筛费用\(2.1090+0.000007\)，推出命题中的严格系数\(0.0059\)。正文计算的\(0.0420627\)使用更紧的普通筛费用。

第2节主特征、换筛主项和第3节Mertens等估计共用真实ζ积分误差。显式公式的非平凡零点和使用Mathlib的ζ零点及解析重数。本原Dirichlet零点质量和积分显式公式同样用实际零点和解析重数。[ζ积分公式](ChenSections/IntegratedZetaPerronFormula.lean) · [Dirichlet质量](ChenSections/DirichletPoissonZeroMass.lean) · [本原特征积分公式](ChenSections/DirichletWindowFormulaCritical.lean)

## 在Lean4.35.0复核

本项目固定Mathlib提交`56a005855ea17e0b0958f73ec801ae140b0a1679`，可选的已证GRH入口固定`lsernau/grh-lean`提交`72fead102f663d5c7a407964a13dc0cf9d977207`。源码脚本各自记录所用Weil、Hadamard与线性筛校准库的固定版本。三份脚本在当前目录生成Lake所需的依赖源码。[上游GRH入口](https://raw.githubusercontent.com/lsernau/grh-lean/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Main.lean)

```sh
python3 -B UpperMassProofDependency.py
python3 -B ZetaHadamardDependency.py
python3 -B Zeta23Dependency.py
lake exe cache get
lake build ChenSections ChenSections.CheckedUpstream
lake env lean AuditCore.lean
lake env lean Audit.lean
lake env leanchecker -v ChenSections
```

16核Codespace的运行环境、源码哈希、完整构建输出、逐模块内核重放和逐条公理审计位于`verification`。[环境](verification/environment.log) · [构建](verification/build.log) · [内核重放](verification/kernel.log) · [公理审计](verification/axioms.log) · [源码SHA256](verification/sources.sha256)

2064条导出定理的审计接受`propext`、`Classical.choice`和`Quot.sound`，376个项目模块均完成内核重放。三个独立证书可以用`python3 -B`逐个运行`certificates`目录下的Python程序复算。[普通筛复算](verification/ordinary_rows-replay.log) · [导子矩复算](verification/lower_conductor-replay.log) · [换筛外和复算](verification/lower_switched_outer-replay.log)
