# 通过 Rabin 自动机公理化 ATL*

[中文](README.zh-CN.md) | [English](README.md)

本项目用 Lean 4 形式化交替时间时序逻辑 ATL* 原始纯未来语言的 Hilbert 演算。固定非空有限玩家集，状态公式可推导当且仅当它在采用完美回忆纯策略的并发博弈结构中有效。每个一致公式都有一个世界有限、且每个世界中每名玩家的动作也有限的模型。项目还给出 CTL* 加一步联盟能力（Next）片段的演算与完备性证明。

[主定理](ATLRabin/MainTheorems.lean) · [固定字母表演算](ATLRabin/Calculus/FixedCalculus.lean) · [证明导航](docs/PROOF_MAP.md) · [公理审计](Audit.lean)

## 定理

在 `ATLRabin.Paper` 中取 `s : State (players + 1) Nat`。

| 声明 | 结论 |
|---|---|
| `completeness s` | `Provable s ↔ Valid.{0,0} s`，无需假设自动机、模型、辅助证书或已有完备性定理 |
| `soundness s` | 可推导蕴含有效，世界和局部动作类型可处于任意宇宙层级 |
| `consistent_iff_finite s` | `¬ Provable s.neg ↔ FiniteModel s`，世界与动作均有限 |
| `finite_countermodel s` | 任意宇宙层级的无效性都有小型有限反模型 |
| `next_completeness` | 基础演算对 CTL* 加一步联盟能力片段已经完备 |

[状态和路径语法](ATLRabin/Semantics/StrategicSyntax.lean)区分联盟当前的选择与对手同时作出的选择。策略可以查看已观察到的全部世界历史，无法读取对手的隐藏动作。嵌套联盟公式在当前世界重新选择策略。有效性无需有限博弈或有限记忆假设。这里证明单公式的弱完备性，无限前提集的强完备性不在结论内。

## 证明路线

1. **化简路径目标。** 分别将未来 LTL 模板及其否定化为过去观察上的有限 Rabin 条件。接受对须同时见证禁止访问仅出现有限次、要求访问出现无限次。有限线性推导树验证正规形和边条件中过去算子的消去。见[正负证书](ATLRabin/Automata/PaperCertificates.lean)。
2. **引入与消去见证。** [GW](ATLRabin/Semantics/SchemaSound.lean) 给出 `ℰ → 𝒢`，从局部标记推出原策略断言。当辅助标记对原结论新鲜时，[GE](ATLRabin/Semantics/SchemaElimination.lean) 从 `ℰ → χ` 推出 `𝒢 → χ`。证明在保持所有旧公式的前提下扩张模型，原模型中随意指定的标记未必满足 ℰ。
3. **构造有限博弈。** Reynolds 的 CTL* 基础和一步联盟表示给出有限并发模型。从最内层开始消去策略可处理任意嵌套。限制每次替换的有限字母表，就得到固定可数原子集上的演算。见[依赖图](docs/PROOF_MAP.md)。

## 构建与验证

[lean-toolchain](lean-toolchain) 固定 Lean 4.33.0-rc1。仓库只有一个 Lake 包，无外部 Lean 包依赖。

```sh
lake build
lake env lean --trust=0 Audit.lean
python3 scripts/check.py --clean --replay --fresh
```

最后一条命令扫描占位证明与不安全捷径，核对所列定理的传递公理依赖，回放每个项目模块，在新内核环境中重建主定理及其导入。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。源码包含线性推导树证书检查，暂未提供能读取任意序列化 ATL* 证明的独立程序。

可先阅读 [Rabin、新鲜性和同时选择测试](ATLRabin/Tests/PaperTests.lean)及[否定 GW 逆命题的单世界反例](ATLRabin/Tests/MainTests.lean)。

## 相关工作与来源

Mingzheng Lu 的 [ATLstar-Lean](https://github.com/ming65313/ATLstar-Lean) 同样研究完美回忆纯策略语义下的完整 ATL*，其首个项目采用有限记忆与见证替换规则，见[引用信息](https://github.com/ming65313/ATLstar-Lean/blob/main/CITATION.cff)。该仓库还证明在原语言中，有限个固定规则模板配合定理层一致替换无法得到可靠且完备的演算。本项目独立采用 Rabin 正规形和保守扩张，没有导入该库，也不主张首次公理化或首次 Lean 形式化。

数学背景包括 Mark Reynolds 的 [*An axiomatization of full Computation Tree Logic*](https://doi.org/10.2307/2695091) 与 Ian Hodkinson、Mark Reynolds 的 [*Separation — past, present, and future*](https://www.doc.ic.ac.uk/~imh/papers/sep.pdf)。据作者记录，Astra 6 于 2026 年 11 月 17 日生成自然语言证明初稿，12 月 8 日实现，12 月 11 日检查。

## 贡献者

[FinalFantasy27](https://github.com/FinalFantasy27)
