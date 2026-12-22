# 四维共同光滑法扇多面体的格点分解（Lean 4 形式化）

[English README](README.md)

本仓库给出四维共同光滑法扇 Oda 猜想（同扇情形）的完整零 `sorry` Lean 4 形式化验证。工程入口为 [Oda4D.lean](Oda4D.lean)，命名空间为 `Oda4D`，基于 Lean `4.36.0` 与 Mathlib `v4.36.0`，并复用三维基础库 [`CommonFan`](https://github.com/LearnChtholly/oda-smooth-3d-lean)（提供任意维加权局部格盒覆盖判据与三维基础情形）。

## 主要形式化结论

核心定理位于 [Oda4D/Main.lean](Oda4D/Main.lean)：

- **四维同扇格点加法**：
  - `Oda4D.oda_4d_common_fan` 与逐点 Minkowski 和集合等式 `Oda4D.oda_4d_common_fan_set_eq`：对任意共享同一光滑法扇 $F$ 的满维光滑四维格多面体 $P, Q \subset \mathbb{R}^4$，均有
    $$(P + Q) \cap \mathbb{Z}^4 = (P \cap \mathbb{Z}^4) + (Q \cap \mathbb{Z}^4).$$
  - 同时提供逐点集合等价引理 `SmoothPolytopeD.add_toSet_eq` 与 `SmoothPolytopeD.smul_toSet_eq`。
- **四维光滑格多面体的整数分解性质（IDP）与有限族推广**：
  - `Oda4D.smooth_4d_idp` 与字面倍体形式 `Oda4D.smooth_4d_idp_dilate`：每个满维光滑四维格多面体都具有整数分解性质（对所有整数 $m \ge 1$，$(mP) \cap \mathbb{Z}^4 = P \cap \mathbb{Z}^4 + \cdots + P \cap \mathbb{Z}^4$）。
  - `Oda4D.oda_4d_common_fan_list`：任意非空有限个同扇光滑四维格多面体满足格点加法。

## 编译与验证

克隆仓库后在根目录执行：

```bash
lake exe cache get
lake build Oda4D
lake env lean Verify4D.lean
```

- **公理审计**（见 [Verify4D.lean](Verify4D.lean) 与 [Axioms.txt](Axioms.txt)）：全部 22 个核心定理的 `#print axioms` 输出均严格仅依赖 Lean 标准公理 `[propext, Classical.choice, Quot.sound]`，全库 0 处 `sorry`、0 处自定义公理、0 处 `native_decide` / `unsafe`。
- **非空洞见证**（[Verify4D.lean](Verify4D.lean)）：显式构造了标准四维单形 $\Delta_4$（`fanDelta4`、`unitSimplex4`），并对主定理与 IDP 推论做了具体实例化检查。

## 模块结构

| 模块 | 内容 |
|---|---|
| [Oda4D/Defs.lean](Oda4D/Defs.lean) | 任意维光滑扇 `SmoothFanD d`、光滑格多面体 `SmoothPolytopeD F`、$2^d$ 角点判据与局部格盒判据 |
| [Oda4D/Combinatorics.lean](Oda4D/Combinatorics.lean) | 不交交叉对引理与贪心整数/分块分配 |
| [Oda4D/Geometry.lean](Oda4D/Geometry.lean) | 质量转移判据、光滑多边形拐点界、单形抬升代价与统一最小缺角分类（$k \ge 2$） |
| [Oda4D/LinkFan4D.lean](Oda4D/LinkFan4D.lean) | 链环扇降维至三维 `CommonFan.oda_equal_smooth_normal_fan`，边界、两层板与两平面分解 |
| [Oda4D/BoxTemplates.lean](Oda4D/BoxTemplates.lean) | 全部 29 个四维单模局部盒模板（$|\det|=1$）、精确代价与 16 角点封装 |
| [Oda4D/Criteria.lean](Oda4D/Criteria.lean) | 下降单形、一步终端面、多高度转移判据、两层群判据、双指定质量引理与终端四面体引理 |
| [Oda4D/Planar.lean](Oda4D/Planar.lean) | 光滑二维扇可选星形细分下的平面多边形加法引理 |
| [Oda4D/MiddleCone.lean](Oda4D/MiddleCone.lean) | 平行端面中截面结构、任意维单形中截面窄投影分解与中截面缺角分解 |
| [Oda4D/Slices.lean](Oda4D/Slices.lean) | 单形纤维丛分解、首带结构、小最大值棱柱与光滑二维面矩形引理 |
| [Oda4D/Narrow.lean](Oda4D/Narrow.lean) | 维面恒等式与和为二 / 宽为二高余维窄投影分解 |
| [Oda4D/Unmarked.lean](Oda4D/Unmarked.lean) | 不含标记三角形顶点处的局部盒构造（$[0,1]^4$、$2\Delta_3$、三棱柱与中截面） |
| [Oda4D/Tetrahedron.lean](Oda4D/Tetrahedron.lean) | 目标深度 $\ge 5$ 与标记四面体局部盒构造（含活跃三元组与例外四面体） |
| [Oda4D/Complementary.lean](Oda4D/Complementary.lean) | 标记三角形目标深度 $\ge 5$ 与两互补标记三角形交点构造 |
| [Oda4D/SingleMarkPos.lean](Oda4D/SingleMarkPos.lean) | 接收者 / 塌缩容量 / 接收者匹配引理，以及双正斜率单标记三角形（含统一双收缩盒） |
| [Oda4D/SingleMarkZero.lean](Oda4D/SingleMarkZero.lean) | 单零斜率单标记三角形（1 / 2 / 0 个共享标号与塌缩单点情形） |
| [Oda4D/Main.lean](Oda4D/Main.lean) | 关联关系总装与主定理、集合等式、有限族、IDP 及逐点等价桥接引理 |
| [Verify4D.lean](Verify4D.lean) | 公理审计脚本与标准四维单形 $\Delta_4$ 非空洞见证 |
