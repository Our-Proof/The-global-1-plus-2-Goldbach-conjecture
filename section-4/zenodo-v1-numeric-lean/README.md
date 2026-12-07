# Zenodo 24603388 v1 — Section 4 数表、Lean 源码与 2026-12-04 复算结果

本目录是[Zenodo 24603388 v1](https://zenodo.org/records/24603388)第4节数表复核包的GitHub版本。原始上游文件复用本仓库的`section-4/`，其冻结提交为[`d5de7d8`](https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture/tree/d5de7d8279fa276736c7413eae9557bd59670378/section-4)。复核目录和日志引用保留生成时的名称。

**可证范围**：已冻结的 104 runs、2,019 个闭区间、10,675 条候选；从 43 到 4600 的连续实数区间覆盖，每格至少一个候选的四项**打印界**之差严格为正，最小值为 11896/10^9（0.000011896）。这是对表的验收；未证明表中的数确实界住真实普通筛和及真实三重和。因此不是命题 4.1 或定理 4.2 的完整无条件证明。

- `lean/`：14 个 Section4 模块，另有 Section4.lean 入口与 Audit.lean，共 **16 个 .lean 文件**，Lean 4.30.0 的 toolchain、Lake 配置及固定的 mathlib 依赖。核心声明 `Section4.paper_chain_checked`、`Section4.paper_covers_real`、`Section4.every_printed_margin_at_least` 与 `Section4.minimum_is_attained` 在 `lean/Section4/CertificateResults.lean`；`lean/verification/kernel.log` 为当日内核重放记录。
- `lean/certificates.json`：含全部候选、参数、四项数据及所选候选；`results/cells-2019.csv` 每格一行，只列该格选定候选，端点为精确分数，四项数值与余量的分母为 10^9。`results/runs-104.csv` 每组一行，指向逐次复算日志。
- [上一级 `section-4/`](../) 固定到 d5de7d8279fa276736c7413eae9557bd59670378：104 份作者原始数值日志及同版本验证器、参数、说明，共 121 个文件，逐个与数值证书的来源 SHA-256 比对。这些作者原始日志与我们重放产生的日志分开存放。
- `lean/verification/records-audit.log`：只读旧收据，0.08 秒，12 MiB。`lean/verification/replay-all/`：24 个单核工作槽，103 runs / 2,011 格（不含 095），562.946 秒，采样总峰值 3,390.47 MiB（3.31 GiB）。`lean/verification/replay-095.log`：095 单独复算其余 8 格，35.85 秒，峰值 77,612 KiB。两段实测执行时间相加 = 598.796 秒；实际首尾约 12 分钟。作者日志的 elapsed 合计 22,565.11 秒（6 时 16 分 5.11 秒），不是并行墙钟。`lean/verification/full-check-time.log` 为冻结 Lean 工程在已有依赖下的构建复核计时：2:43.82，不是全库或全命题的耗时。

## 校验与复查
在本目录用 `shasum -a 256 -c SHA256SUMS`（Linux 可用 `sha256sum -c SHA256SUMS`）检验所有交付文件；这个清单不自哈希。Windows上请以`git -c core.autocrlf=false clone`检出，保留校验所需的原始换行字节。若上游目录日后更新，可从上述冻结提交取出原始`section-4/`作为复核输入。原冻结 Lean 包 SHA-256：`dc10643810a2e6048cc4bb851342ca9940bfb2e3c1c3a10efa16ea21702d8767`。这里为此次共享挑选冻结的项目与科学凭据，另附固定上游与导出的两张 CSV，所以本 ZIP 的哈希不同于原包。

已有固定 Lean/依赖时，在 `lean/` 执行 `lake build`。需要当日的项目审计流程时，在新的工作副本中执行 `bash scripts/verify_project.sh`；会重新写该工作副本的 `verification/`。在`lean/`中可用以下命令从冻结提交提取只读输入，再比对来源和证书。

```bash
source_dir=$(mktemp -d)
git archive d5de7d8279fa276736c7413eae9557bd59670378 section-4 | tar -x -C "$source_dir"
python3 scripts/extract_certificates.py --source "$source_dir/section-4" --json certificates.json --lean Section4/CertificateData.lean --check
```

如果检出的是浅克隆，先用`git fetch --unshallow`取回冻结提交。

Python ≥3.10；不附 Lean/mathlib 编译缓存。原始输入与本次打包校验均未重跑 104 次数值作业或 Lean 构建。
