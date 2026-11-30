# Erdős #963 的 Lean 形式化

本工程形式化《有限实数集的离散维数下界》的编号结果，包括定理 1.2、1.3 和摘要的二阶增长结论。全文入口为 `Erdos963.lean`，结果汇总在 `Erdos963/Paper.lean`。

## 构建与审计

安装 Elan 后，在仓库根目录执行以下命令。Elan 会按 `lean-toolchain` 选择 Lean 4.34.1，Lake 通过 `lake-manifest.json` 取得锁定的 mathlib 及其依赖。

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

`Audit.lean` 会打印主要定理的声明和公理依赖。预期只列出 `propext`、`Classical.choice` 和 `Quot.sound`。可以用 `lake env leanchecker Erdos963.Paper` 重放全文入口的证明声明。

## 主要声明

| 稿件结论 | Lean 声明 |
| --- | --- |
| 定理 1.2 | `Erdos963.theorem_1_2` |
| 定理 1.3 | `Erdos963.erdos963_second_order_lower_bound` |
| 定理 2.2 | `Erdos963.dispersion_rank_bound` |
| 引理 3.2 | `Erdos963.circle_hitting_probability` |
| 摘要的二阶上界与增长阶 | `Erdos963.erdos963_second_order_upper_bound`、`Erdos963.erdos963_second_order_theta` |

## 源码来源

- `Erdos/` 中的整数模型与剩余类树引理来自 plasma-ai/erdos，固定于 `6ca84eeb1eb98dcb7012e2a628982cfc0b3b809d`。[源码](https://github.com/plasma-ai/erdos/tree/6ca84eeb1eb98dcb7012e2a628982cfc0b3b809d/lean/Erdos/Problem963)
- `ErdosProblems/` 中的平衡模标签依赖来自 plby/lean-proofs，固定于 `8822f7ddef30fadbd92e1c6ab4ed897af356af5e`。[源码](https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems)
- `OAI/` 中的加性大筛模块来自 openai/math，固定于 `3344da59991ed94f9ba711217b29c1d760badfa6`。[源码](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/Ostmann)
