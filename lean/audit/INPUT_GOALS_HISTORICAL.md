# Lean 目标与接口

## 当前状态：有限镜段展开包已合入生产并验收（其余证明暂停）

本节取代下方历史状态。继第一极限包后，本批新增113模块，生产共337模块；仅改已有FiniteEscape和roots，其余223旧源全部保留，尤其WeakLimit三叶组合、第一极限、强导数、冻结定义及主定理类型不变。FiniteMirrorUnfolding结构同名同体迁至FiniteEscapeBase，展开存在原目标已实际闭合。来源/备份/最终diff见[有限镜段合入交付](verification/finite-mirror-merge/delivery.md)。

**生产 `lake build FiniteEscape Q32FiniteMirrorDeliveryAudit ProjectAudit` exit0（630.24秒），随后 `lake build proj` 全337模块exit0，新鲜实际依赖审计exit0。** [构建证据](verification/finite-mirror-merge/build-evidence.json)、[调用/公理/四叶](verification/finite-mirror-merge/integration-audit.log)。顶层已审diff并独立复核340项源码/配置指纹与成功快照一致，不重复构建。有限展开、第一极限、flow强导数均无sorryAx且被主证明实际调用。主定理尚剩4个直接未证叶（系数估计1项、弱极限3项），全文仍未闭合。

| 节点 | 生产声明/文件 | 当前状态与负责人 |
| --- | --- | --- |
| AK | [FlatSupport](../src/FlatSupport.lean)：`Q32.FlatSurface.bounded_baseCompact_memLp_two` | 已验收，无sorryAx；analysis |
| A2 | [ParallelVanish](../src/ParallelVanish.lean)：`Q32.FlatSurface.parallel_l2_modes_vanish` | 已验收，无sorryAx；analysis |
| A1 | [FourierParallel](../src/FourierParallel.lean)：`Q32.FlatSurface.all_fourier_coefficients_parallel` | 实际组合已接，4分析叶未证；analysis |
| A | [CompactRigidity](../src/CompactRigidity.lean)：`Q32.FlatSurface.compact_support_rigidity` | A2(AK,A1)实际调用，因A1含sorryAx；analysis |
| F | [FiniteEscape](../src/FiniteEscape.lean)：`Q32.Geometry.finite_globalTrace_escape` | unfolding存在构造已验收无sorryAx，F实际调用A仍含4分析叶；geometry |
| L/LC | [LocalEscape](../src/LocalEscape.lean)：`Q32.Geometry.locally_finite_globalTrace_escape` / `globalTrace_mem_component_closure` | L接F及整段截断仍含sorryAx；LC已验收无sorryAx；geometry |
| 动力学桥 | [BilliardBridge](../src/BilliardBridge.lean)：`Q32.Billiard.regular_iff_globalTrace`、`position_realizes_globalTrace`、`globalTrace_unique` | 三者均已验收无sorryAx；foundation |
| 概率核心 | [ConfigurationTransport](../src/ConfigurationTransport.lean)、[PoissonEventMeasurable](../src/PoissonEventMeasurable.lean)、[PoissonGeometry](../src/PoissonGeometry.lean) | 实际transport/rebox/槽位匹配、canonical Borel/pullback、真实state事件可测及GP已接，无sorryAx；foundation |
| S | [StationaryTransfer](../src/StationaryTransfer.lean)：`Q32.origin_direction_average` | Tonelli及真实平稳性已证；L的四分析叶传递至S；foundation |
| R | [RotationTransfer](../src/RotationTransfer.lean)：`Q32.uniform_fixed_direction` | 原签名已验收无sorryAx；上游haverage仍由S实例化，不表示主定理闭合；rotation |
| M | [ProjMain](../src/ProjMain.lean)：`Q32.poisson_mirror_escape` | 原声明/组合未改，实际可达A/F/L/S/R，仍sorryAx；lead |

### 本批已关闭的两个目标

- [FourierParallelFirstLimit](../src/FourierParallelFirstLimit.lean)：`Q32.FlatSurface.FourierParallel.good_average_smoothing_first_limit`，原签名无变，实际调用纵向平滑图→横向/模式识别→尺度构造与弱提取，生产公理仅标准三项，已验收。
- [FourierParallelFlowTests](../src/FourierParallelFlowTests.lean)：`Q32.FlatSurface.FourierParallel.flowChartTest_has_strong_derivative`，原签名无变，经ChartStrongVerified实际闭合；三共享定义同名同体迁至FourierParallelChartTestDefs，配对积分既有证明保留。生产公理仅标准三项，已验收。
- [独立实际调用审计](verification/first-limit-merge/integration-audit.log#L1-L16)确认两目标均由主证明实际引用，非只导入未使用。两中层原证明批次仍停工；本次合入不自动恢复剩余任务。

### 有限展开已关闭

[FiniteEscape](../src/FiniteEscape.lean)：`Q32.Geometry.finite_mirror_unfolding_exists`原声明不变，实际调用`q32_verified_finite_mirror_unfolding`；原结构字段迁Base不变。真实内在完成/锥面/测度/流/折回链已接，公理仅标准三项；[新鲜审计](verification/finite-mirror-merge/integration-audit.log#L1-L10)确认主证明实际调用。此节点已验收，不等于依赖A的有限逃逸已闭合。

### 实际剩余四叶（由编译proof依赖审计确定）

1. [FourierParallelRegularity](../src/FourierParallelRegularity.lean)：`Q32.FlatSurface.FourierParallel.bounded_local_invariant_coefficient_estimate`，analysis，未证。
2. [FourierParallelWeakLimitTests](../src/FourierParallelWeakLimitTests.lean)：`Q32.FlatSurface.FourierParallel.chartTest_orthogonal_coefficient_test`，weak-limit，未证。
3. [FourierParallelWeakLimitModeP](../src/FourierParallelWeakLimitModeP.lean)：`Q32.FlatSurface.FourierParallel.chart_test_modeP_pairing_representation`，weak-limit，未证。
4. [FourierParallelWeakLimitModeB](../src/FourierParallelWeakLimitModeB.lean)：`Q32.FlatSurface.FourierParallel.chart_test_modeB_pairing_representation`，weak-limit，未证。

后三叶实际接入原`endpoint_pairing_tendsto_of_uniform_derivatives`父目标；按责任可归为弱极限一个块，但不是已证明的一叶。全部剩余证明继续暂停。

### 保留的额外责任与候选边界

- 全相空间a.e.GlobalTrace存在（包括有界分支）仍未完成，独立归geometry；不是R当前必需前驱，不从L无界域逃逸推导。
- 推论1.2阈值接口、§5水平竖直反例仍待形式化；全文目标没有缩成仅1.1。
- 总化position的全部实时间联合可测性尚未独立证明；当前事件可测性实际走可数state判据。
- lean_next四新模块与WeakLimit父组合已在停工前迁入生产，本次原样保留并修正一行API，实际生产验证成功；其三数学子叶尚未证。旧105模块/原五叶证据仅作历史记录。

---
## 历史过程记录（以下完成状态不代表当前源码）

## 原文与验收边界

- 唯一论文：[Q3_2_proof.pdf](../papers/Q3_2_proof.pdf)，2026-11-25 v1.1，10页。已完整通读；[文本提取](paper-extracted.txt)只作检索辅助，公式疑义以PDF为准。
- 输出工程：`/Users/ziegel/Documents/Qilin/probability and statistics research/Q3.2-泊松镜面/lean_new`；唯一工程流 foundation。
- 参考工程：`../lean`，仅复用数学材料，不继承旧任务状态。当前旧材料中的抽象条件引理不等于真实镜段模型的定理。
- 源目录 `src/`；模块名等于文件名。工具链、mathlib 与路由见 [routing.md](routing.md)。
- 已审定F005真实Raw泊松模型、任意长度环境反射递归及事件定义。定理1.1、S、R已落Lean源码，首次 `lake build ProjMain` 退出0，S、R→M已编译对齐；S/R尚含sorry，M公理审计仍含sorryAx，不能验收。下表区分已落源码与尚属规划的声明；编译通过不等于证明完成。

## 目标语义（不得弱化）

主定理1.1（第2、8–9页）：对每个固定 ε>0、任意模π倾角概率分布 μ，在强度1的独立标记泊松镜段环境中：

1. 几乎每个环境的归一化角积分 `∫ I(ω,α) dα/(2π)` 等于真实原点空隙分支无界事件的指示函数。
2. 角平均逃逸概率等于原点空隙无界概率。
3. 若 μ 为均匀倾角分布，则对每个确定性 α，逃逸概率等于空隙无界概率，且无界空隙中不逃逸事件概率为零。

逃逸仅为正时间位置范围无界，不是位置范数趋于无穷。ε 的满测集逐 ε 给出；固定方向结论的量词不交换成“几乎处处所有方向”。真实镜段反射动力学、原点空隙分支、随机环境分布、可测性、协变性均须实际实现或证明，不能把这些证明义务藏为定义字段。定理1.2明确以题目给定的渗流阈值性质为条件，不新造临界点结论；该外部几何性质须单独披露，不加未经授权的公理。

## 按原文倒推的分块

以下声明路径/全名为规划名，待定义审定后冻结，状态均不能作完成依据。定义的自由数据与需要证明的数学性质分开。

| 节点 | 拟定文件 / 声明全名 | 原文 | 直接依赖与职责 | 负责人 | 状态 |
| --- | --- | --- | --- | --- | --- |
| D | `src/Defs.lean`（类型和定义，不是定理节点） | §1、§2.1、§3、§4 | 平面、模π倾角、镜段、环境、空隙、真实轨迹及泊松模型签名；复杂对象分模块前须审定 | foundation | 初步几何已验收；复杂定义进行中 |
| A | `src/CompactRigidity.lean` / `Q32.FlatSurface.compact_support_rigidity` | 定理2.1，第2–7页 | 连通适当无边界定向有限锥点、至少一欧氏端；真实保测满测全时测地流；有界底空间紧支撑不变量为零。直接调用A1、A2、AK | analysis | A1/A2/AK→A已编译对齐且顶层恢复后核对；三子sorryAx未消除 |
| A1 | `src/FourierParallel.lean` / `Q32.FlatSurface.all_fourier_coefficients_parallel` | 命题2.5，第5–7页 | A的原始假设推出实际chart Fourier积分系数在chart target内弱平行 | analysis | 声明已编译对齐；恢复后批准中层继续拆分证明 |
| A2 | `src/ParallelVanish.lean` / `Q32.FlatSurface.parallel_l2_modes_vanish` | 定理2.1收尾，第7页 | 真实曲面、真实局部乘积测度、全局L²与弱平行推出函数a.e.为0；不输入流或L∞ | analysis | 声明已编译对齐；恢复后批准中层继续拆分证明 |
| AK | `src/FlatSupport.lean` / `Q32.FlatSurface.bounded_baseCompact_memLp_two` | §2.1，第3页 | 真实几何/局部测度公式推出紧完成底支撑测度有限，再由L∞得L² | analysis | 声明已编译对齐；恢复后批准中层继续拆分证明 |
| F | `src/FiniteEscape.lean` / `Q32.finite_mirror_escape` | 定理3.1，第7–8页 | 实际有限镜段双倍曲面与折叠，奇点零测和流全时保测；正向有界集有限测度→模零不变；调用A | 待派中层 | 待定 |
| L | `src/LocalEscape.lean` / `Q32.Geometry.locally_finite_globalTrace_escape` | 命题4.1，第8页 | 任意GP局部有限、长度一致有界环境，a.e.相状态若属无界空隙则存在无界GlobalTrace；S须实际调用三物理桥转成TrueEscape | geometry | 已派工；L/LC→S迁移后编译对齐，仍未证 |
| LC | `src/LocalEscape.lean` / `Q32.Geometry.globalTrace_mem_component_closure` | §4，第9页 | 任意环境、GlobalTrace的每个非负时刻位置都在初点空隙闭包；不要求GP，不将囚禁作为数据字段 | geometry | 已派工；L/LC→S迁移后编译对齐，仍未证 |
| P | `src/PoissonModel.lean` / `Q32.poisson_model_properties` | §4，第8–9页 | 强度1独立标记模型、局部有限、一般位置、原点不在镜面、真实事件可测、平移平稳与均匀时旋转不变；不得用任意给定事件替代 | 待派中层 | 待定 |
| S | `src/StationaryTransfer.lean` / `Q32.origin_direction_average` | §4，第9页，(1)–(2) | 输入仅μ、概率实例、ε>0，返回真实directionAverageStatement与averagedProbabilityStatement之合取；须继续拆L、P、Tonelli与闭包囚禁 | foundation | 进行中；已交权，源码暂sorry |
| R | `src/RotationTransfer.lean` / `Q32.uniform_fixed_direction` | §4，第9页，(3) | ε>0、真实均匀模型的directionAverageStatement及固定α→uniformFixedDirectionStatement；角平均条件由M实际用S实例化 | rotation | 进行中；已派工，源码暂sorry |
| M | `src/ProjMain.lean` / `Q32.poisson_mirror_escape` | 定理1.1，第2页 | 输入仅μ、概率实例、ε>0；实际调用S，均匀分支subst μ后将hdir传R，返回(1)(2)及μ均匀时逐固定方向(3) | lead | 组合已编译对齐；依赖S/R的sorryAx，尚未验收 |
| C | `src/ProjMain.lean` / `Q32.escape_below_threshold` | 推论1.2，第2页 | 调用M与题目给定的阈值性质；明确条件化几何输入及非退化适用域 | lead | 待定 |
| H | `src/AxialCounterexample.lean` / `Q32.axial_horizontal_no_escape` | §5，第9页 | 半水平半竖直倾角、固定水平方向；一维Poisson穿线点左右最近邻形成囚禁，逃逸概率为0 | 待派中层 | 待定 |

### 用户准予恢复后的核对状态

- 四流已按原写权恢复；先审停工候选与未编译改动，不将历史成功证据用于当前未验证输入。
- analysis：顶层已读三子/A源码、核心几何测度流合同及[日志](../streams/analysis/outbox/complex-current-build.log)，独立复核Defs与五分析源SHA256均与[交接](../streams/analysis/outbox/complex-interface-handoff.md)一致。接受A1/A2/AK→A接口对齐，准进入分解证明；三子及A仍含sorryAx。
- geometry：批准[直接分解](../streams/geometry/outbox/direct-decomposition-proposal.md)与GeometryTraceClosure/GeometryWholeSegments/FiniteEscape/GeometryLocalTrace四模块。L将由带vacant前提的a.e.迹存在+无界分支上任意迹无界组合；LC由初始germ、普通反射germ、无撞射线闭端点组合。尚待实现与编译。
- 新增待证接口 `Q32.Geometry.locally_finite_globalTrace_ae`（GeometryLocalTrace）：全相空间a.e.存在物理迹，必须实际由上述带vacant前提的存在定理加镜并零测推出；覆盖有界分支，不能从L逃逸结论推得。geometry负责，foundation后续接原点正则性。
- foundation：先复核F007/F008候选与F009未编译草稿，再按新输入重验S；rotation先正式验R005，再等共享依赖稳定集成R。下列F006/R001段为历史已接通快照，不表示停工后所有当前源已验。旧工位写权已收回各中层，恢复后另登记，不继续沿用历史工位授权。

### S的实际分解（F006首轮及模块迁移后均已编译）

已核当前[组合源码](../src/StationaryTransfer.lean)与[F006状态](../streams/foundation/outbox/F006/composition-status.md)。首轮单文件组合 `lake build StationaryTransfer` exit0；同名声明迁入六辅助模块后重验 `lake build StationaryTransfer` exit0，34.289秒；[日志](../streams/foundation/outbox/F006/build-1795792040742984000.log)、[哈希证据](../streams/foundation/outbox/F006/evidence-1795792040742984000.json)。L/LC写权已正式交geometry；F007期望/Fubini与F008轨迹唯一性分别交foundation工位，源单写权在其流看板登记。

- `Q32.SAssembly.trueEscape_of_globalTrace_unbounded`：逐一实际调用 `Q32.Billiard.regular_iff_globalTrace`、`position_realizes_globalTrace`、`globalTrace_unique`，将无界物理轨迹接到固定TrueEscape。
- `Q32.SAssembly.trueEscape_in_unboundedComponent`：实际调用物理实现桥与LC闭包囚禁，并用闭包有界性及逃逸谓词等价。
- `Q32.SAssembly.ae_no_bad_phase`：实际调用 `Q32.SModel.poisson_ae_geometry`、L及第一接线引理。
- S实际调用 `Q32.SMeasure.direction_average_of_phase_null`、`averaged_probability_of_direction_average`，以及 `Q32.SModel.bad_phase_measurable`、`escape_phase_measurable`、`unbounded_position_measurable`、`bad_probability_stationary`；输入仍只有原模型参数。
- 十二条子声明暂未证，S与接线仍传播sorryAx。除L/LC将交geometry外，三物理桥由foundation的BilliardBridge单写，真实几何/可测/平稳及Tonelli分别在PoissonGeometry/PoissonEventMeasurable/PoissonEventStationarity/StationaryTonelli，声明与负责人已明确，迁移后精确编译边待更新。

### R005恢复后叶子交付

- [RotationGeometry](../src/RotationGeometry.lean)：`Q32.RotationGeometry.flightStep_rotate`与`Q32.RotationGeometry.globalTrace_rotate`由rotation中层亲审并正式验收；后者实际调用前者，保留首次碰撞、唯一普通内点、非切向、free尾与无限时钟覆盖。
- 顶层已读[审查记录](../streams/rotation/outbox/R005-resume/review.md)与[构建证据](../streams/rotation/outbox/R005-resume/build-evidence.json)：`lake build RotationGeometry` exit0，11.00秒，输入指纹前后一致，两目标打印仅标准三公理，无sorryAx。当前记录是两条几何声明的局部交付，不是整个R验收。
- RotationTransfer最新集成仍待共享依赖稳定；TrueEscape与配置事件协变、真实配置law transport及共享桥尚须接入。

### R的已编译直接分解（R001快照）

当前声明均在 `src/RotationTransfer.lean`，负责人rotation，除注明外待证明；完整命名空间前缀 `Q32.RotationTransfer.`。

| 声明 | 职责/状态 |
| --- | --- |
| `joint_escape_measurable` | 真实原点逃逸事件联合可测，最终由foundation共享相空间可测桥接入；待证明 |
| `unbounded_measurable` | 真实原点无界事件可测，共享桥；待证明 |
| `uniform_configuration_rotation_invariant` | 实际计数配置推前law旋转保测；待证明 |
| `bad_configuration_bridge` | 真实bad事件配置可测因子化及旋转协变；待证明，当前签名为所有ambient配置上精确协变 |
| `escape_subset_unbounded` | 实际TrueEscape→空隙无界，须接物理实现与闭包桥；待证明 |
| `average_bad_zero` | 在显式可测和haverage输入下由Tonelli得bad概率角积分0；工位average-zero进行中，当前独占该源文件 |
| `bad_probability_rotation_invariant` | 已实际调用配置bridge与law，编译对齐；依赖sorryAx |
| `fixed_bad_zero` | 已实际调用旋转常值概率并用概率角测度，编译对齐；依赖sorryAx |

R实际调用average_bad_zero、fixed_bad_zero及escape_subset_unbounded并用集合差零测得概率等式。顶层已读源码及[R001构建证据](../streams/rotation/outbox/R001/build-evidence.json)（exit0）；仍有六占位，不作证明验收。辅助三模块已授权，待工位写权交回后才可迁移，防并发覆盖。

### 组合边（逐项区分接口与证明）

- **S→M、R→M已对齐**：实际调用见[主组合](../src/ProjMain.lean#L25-L29)，[完整构建日志](verification/main-interface-build.log)、[输入哈希及退出码](verification/main-interface-evidence.json)。R的haverage由S实际返回的hdir实例化，没有向最终主定理用户索取。
- 下列其余规划边尚未对齐，不能以数学意图冒称已调用。

- A1、A2、AK → A；A → F；F → L；L、P → S；S、P → R；S、R → M；M → C。
- A的[定义/签名提案](../streams/analysis/outbox/interface-proposal.md)§3–6已通过顶层语义审定：ConeRaw真商距离小球、真实方向商丛、FlatMeasures局部公式、固定conull全时局部直线保测流；仍待本项目elaboration。A的实际组合按提案调用A2(AK,A1)，三条子证明可暂占位，编译并核对前不派证明卡。§3负责构造这些对象，面积/流contract不能成为全文未实例化参数。
- H使用真实P模型，但不依赖A；其小ε无界空隙正概率部分同样明确引用几何阈值条件。
- 这些箭头目前只描述数学依赖。只有对应Lean组合实际调用且编译通过，才能标“已对齐”。

## 启动准备及复用审查

foundation已交工程与初步几何，顶层已审定[复杂定义草案](../streams/foundation/outbox/interface-proposal.md)：批准具体单位格Poisson乘积律→去标签计数配置、任意长度环境上的真实first-contact反射递归、free无限直线尾段和显式奇点/累积异常；最终事件绑定TrueEscape，不接受任意事件字段。授权PoissonModel、Billiard、BilliardMeasurable的定义实现。RegularInitial的时钟覆盖必须配合singular/invalid吸收、时钟不虚增；无最小命中不等于free（free必须实际无未来镜面命中）。这些是已审语义，尚非已编译复杂签名。analysis流正在起草FlatSurfaceDefs与定理2.1真实几何/流输入。定义完成后落实顶层直接子块声明和组合，编译后才派证明卡。复杂分析块按§2的局部能量→系数正则性→两次极限拆分，由其负责中层决定直接子节点，不在启动时强定所有叶子。

已查看的旧源码：
- `../lean/src/MirrorDefs.lean`：真实闭线段及空隙定义可候选复用；文件明确没有构造反射流。
- `../lean/src/ProbabilityTonelli.lean`：抽象Tonelli/平稳转移工具，可用于S，但须实际证明真实坏事件可测和平稳。
- `../lean/src/GeometryTruncation.lean`：真实集合包含/连通分支单调性可复用；没有轨迹一致性。
- `../lean/src/Foundation.lean`：`forwardInvariant_ae_eq`尚含sorry，不能视作已有证明；已另读 `../lean/src/FoundationProof.lean`，其中 `Q32.forwardInvariant_ae_eq_proved` 有完整短证明，可直接适配于F的有限测度正向不变集步骤，接入后仍须本次构建审计。

## 编译与公理证据

- 首卡已实测：工程cwd运行 `lake build Defs`，退出码0，14.37秒；olean位于 `.lake/build/lib/lean/Defs.olean`。完整[构建日志](../streams/foundation/outbox/F001/lake-build-Defs.log)与[版本/哈希证据](../streams/foundation/outbox/F001/build-evidence.json)。
- 顶层已通读 `Defs` 与日志，并独立复核工具链、lakefile、manifest、Defs四项SHA256与证据一致；接受初步几何定义，未修改输入，故不重复构建。所审7项打印仅含标准 propext、Classical.choice、Quot.sound，无sorryAx。此结论不覆盖尚未实现的随机模型、反射流和主定理。
- 顶层集成命令（待模块建立）：`lake build ProjMain`。
- 后续每次证据记录源码/工具链/依赖哈希、完整命令、日志、退出码和目标 `#print axioms`。
- `sorryAx`零容忍验收；条件接口完成不算实际模型定理完成。其他外部公理未获授权。
