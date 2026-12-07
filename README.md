# Global 1+2 

[English](#english) · [中文](#中文)

## English

**Our Proof** is a research initiative launched by **X-Region**. The project is jointly led by **Zihao Shen** (University of Oxford) and **Nero Ziyu Li** (Imperial College London), with friends and collaborators contributing to mathematical discussion, proof checking, and computational verification.

[For more information, visit the Goldbach project page.](https://our-proof.com/goldbach)

We develop explicit, reproducible proofs for problems in additive number theory, starting with Goldbach-type representations. Our first focus is extending Chen-type results from sufficiently large even integers to the full range, with analytic bounds and numerical certificates that others can check.

### Research update, 26 November 2026

This week we completed proof (https://zenodo.org/records/24603388) for two results under **Dirichlet GRH**, the generalized Riemann hypothesis for Dirichlet $L$-functions.

- **Global 1+3.** Every even integer $N\geq 4$ can be written as $N=p+m$, where $p$ is prime and $m\geq 2$ has at most three prime factors, counted with multiplicity. A smoothed weighted sieve and a certificate covering 166 closed intervals handle $42.83\leq \log N\leq 12{,}000$. An explicit analytic bound covers the remaining half-line.
- **Global 1+2.** Under the same hypothesis, every even integer $N\geq 4$ can be written as a prime plus either a prime or the product of two distinct primes. The proof improves the error bounds by combining signed sieve coefficients attached to the same primitive character and by using complementary smoothing in Chen's switched sieve. A certificate covers 2,020 closed intervals on $42.83\leq \log N\leq 4{,}600$, and an explicit linear sieve covers $\log N\geq 4{,}600$.

Both proofs meet the published verification of binary Goldbach through $4\cdot 10^{18}$ at the lower end. The numerical checks have been replayed, and we welcome independent review of the proofs and certificates. [Published Goldbach verification](https://sweet.ua.pt/tos/bib/4.12.html)

### Lean formalization of Sections 2 and 3

The Global 1+2 formalization proves the weighted lower bound and its representation corollary for even $N$ with $42.83\leq\log N\leq43$ (Section 2), and the representation-count lower bound $C(N)>0.0059\,U_NN/(\log N)^2$ and its existence corollary for even $N$ with $\log N\geq4600$ (Section 3).

The main Lean theorems take the RH and primitive Dirichlet critical-line statements as explicit hypotheses. A separate entry point supplies the fixed Lean proof of those statements cited in the paper. The recorded verification replayed 376 project modules and audited 2,064 theorems. [Source and reproduction instructions](section-2-3-lean/README.md) · [Verification logs](section-2-3-lean/verification)

### Section 4 numerical and Lean supplement

The [Zenodo v1 supplement](section-4/zenodo-v1-numeric-lean/) includes the numerical tables, 104-run replay logs, and Lean source checking the printed margins and interval coverage on $43\leq\log N\leq4600$.

## 中文

**Our Proof** 是由 **X-Region** 发起的研究项目，由牛津大学的 **Zihao Shen** 与帝国理工学院的 **Nero Ziyu Li** 联合主导。来自多个社群的朋友和合作者共同参与数学讨论、证明审查和数值验证。

[了解哥德巴赫项目详情](https://our-proof.com/goldbach)

我们致力于为加法数论中的问题建立显式、可复核的证明，从哥德巴赫型表示入手。现阶段的重点是把陈氏定理一类适用于充分大偶数的结论推进到全部偶数，并提供可复核的解析界和可复跑的数值证书。

### 本周研究进展（2026 年 11 月 26 日）

本周完成了两份证明稿，https://zenodo.org/records/24603388 ，均以 **Dirichlet–GRH**（Dirichlet $L$ 函数的广义黎曼定理）为前提。

- **全范围 1+3。** 每个偶数 $N\geq 4$ 都可写成 $N=p+m$，其中 $p$ 是素数，$m\geq 2$ 按重数计至多有三个素因子。光滑加权筛和数值证书覆盖 $42.83\leq\log N\leq12{,}000$ 的 166 个闭区间，显式解析估计覆盖其后的无穷尾段。
- **全范围 1+2。** 在同一假设下，每个偶数 $N\geq 4$ 都可写成 $N=p+m$，其中 $p$ 是素数，$m$ 是素数或两个不同素数的乘积。证明按本原特征合并带符号的筛系数，并在陈氏转换筛中使用互补光滑权，从而压低余项。数值证书覆盖 $42.83\leq\log N\leq4{,}600$ 的 2,020 个闭区间，显式线性筛覆盖 $\log N\geq4{,}600$。

两份证明都接上了已发表的二元哥德巴赫验算范围 $N\leq4\cdot10^{18}$。数值检查已复跑，欢迎独立复核证明和证书。[已发表的哥德巴赫验算](https://sweet.ua.pt/tos/bib/4.12.html)

### 第2、3节的Lean形式化

全范围1+2论文的第2节已在Lean中证明偶数 $N$ 在 $42.83\leq\log N\leq43$ 时的加权下界及表示存在性推论。第3节已证明偶数 $N$ 在 $\log N\geq4600$ 时的表示数下界 $C(N)>0.0059\,U_NN/(\log N)^2$ 及存在性推论。

主定理显式接受RH和本原Dirichlet特征的临界线条件，另有入口接入论文所引的固定版本Lean证明。核验记录包含376个项目模块的内核重放和2064条定理的公理审计。[源码与复现说明](section-2-3-lean/README.md) · [核验日志](section-2-3-lean/verification)

### 第4节数表与Lean补充材料

[Zenodo v1补充材料](section-4/zenodo-v1-numeric-lean/)提供数表、104组数值复算日志和Lean源码，核对$43\leq\log N\leq4600$的区间覆盖与表中余量。

## WeChat Official Account / 微信公众号

Search WeChat for **未知领域的研究笔记** to follow project updates.

欢迎在微信搜索公众号 **未知领域的研究笔记**，关注项目进展。

## Acknowledgements / 致谢

Among the first contributors to the Goldbach project were Amber, Shu-Tao Zhang, 安司行, 丰川祥子, 阿飞, 草草, 申小兔, 天平上的五角星, Yu-Tao Hu, Xin Lin, B0ss, soulomoon, RubyYii, wdlpiaoyi, Yingfang Yuan, 流程试用-1124, Junkai Wang, ksnxr, 女巫盲毒预言家, 智慧女神阿库娅, seekvoid, 纽约朱朝阳, and Nero17. We thank them for their help with the Lean formalisation of this paper. [More information about the contributors](https://our-proof.com/goldbach?lang=en)

感谢以上哥德巴赫项目的早期参与者协助本文的 Lean 形式化工作。[贡献者详情](https://our-proof.com/goldbach?lang=en)

## Contact / 联系方式

For the drafts, verification materials, and research enquiries, email [contact@xregion.ai](mailto:contact@xregion.ai).

如需稿件、验证材料或开展研究交流，请联系 [contact@xregion.ai](mailto:contact@xregion.ai)。
