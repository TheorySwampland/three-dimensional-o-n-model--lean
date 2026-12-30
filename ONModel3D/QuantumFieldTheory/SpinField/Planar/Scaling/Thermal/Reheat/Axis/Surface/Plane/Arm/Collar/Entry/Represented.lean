module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Uniform
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Coupling.Convergence.Record
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Density
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Coupling.Chain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Extension.Contraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Square-integrable continuum observations have representatives
on the changing lattice laws. The choice of competitor for each
fixed tolerance is made before refining the mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Recovery.Strong.Mesh (field)
open scoped Topology

variable {β : ℕ → Length.Band} {S : LatticeFamily} {a z : ℕ → Spacing} {μ : FieldLaw 2}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    (r : Realization ρ β μ π G (fun n => field S (fun _ => z n) (a n)))

include r in
theorem represented_of_realization (_hS : IsRawField S) (_h : Reheat.Realization S β a z μ)
    (J : MeasurableSpace (Field 2)) :
    @Represented Ξ (Field 2) _ (instMeasurableSpaceField 2)
      ρ β (@ProbabilityMeasure.toMeasure _ (instMeasurableSpaceField 2) μ) π G J := by
  let _ := instMeasurableSpaceField 2
  intro X _ hX
  let T (n : ℕ) := {w : Config → ℝ // MemLp w 2 (XY.freeState (β n)).toMeasure}
  have hne (n) : Nonempty (T n) := ⟨⟨fun _ => 0,memLp_const _⟩⟩
  let err (n : ℕ) (w : T n) := ∫ ξ, (w.val (π n ξ) - X (G ξ))^2 ∂ρ
  have select (n : ℕ) : ∃ w : T n, err n w < (⨅ v, err n v) + 1 / (n + 1 : ℝ) :=
    let _ := hne n
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (by positivity))
  choose Z hZ using select
  refine ⟨fun n => (Z n).val,fun n => (Z n).property,hX.comp_measurePreserving r.field,
    fun n => (Z n).property.comp_measurePreserving (r.mesh n),?_⟩
  let F n := field S (fun _ => z n) (a n)
  have hF (n : ℕ) : Measurable (F n) := r.measurable n
  refine tendsto_order.mpr ⟨fun _ he => .of_forall fun _ =>
    he.trans_le (integral_nonneg fun _ => sq_nonneg _),?_⟩
  intro ε he
  have hd : 0 < ε/8 := by positivity
  have hx := hX.aestronglyMeasurable
  obtain ⟨Y,hY,hy⟩ := Recovery.Strong.Exterior.dense μ
    (Recovery.Block.Coupling.Convergence.observed hx.measurable_mk)
    ((memLp_congr_ae hx.ae_eq_mk).mp hX) hd
  have hy' : (∫ ω, (Y ω - X ω)^2 ∂μ.toMeasure) < ε/8 := by
    refine lt_of_eq_of_lt (integral_congr_ae ?_) hy
    filter_upwards [hx.ae_eq_mk] with ω hω
    rw [← hω,sub_sq_comm]
  have htY := hY.converges (F := fun n => F n ∘ π n) (fun n => (hF n).comp (r.mesh n).measurable) r.field.measurable r.limit
  have ht' : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [htY.eventually_lt_const hd,ht'.eventually_lt_const hd] with n hn hn'
  let W : T n := ⟨Y ∘ F n,(hY.memLp ((XY.freeState (β n)).toMeasure.map (F n))).comp_measurePreserving
    (show MeasurePreserving (F n) (XY.freeState (β n)).toMeasure _ from ⟨hF n,rfl⟩)⟩
  have hi := ciInf_le (f := err n) ⟨0,by
    rintro _ ⟨w,rfl⟩
    exact integral_nonneg fun _ => sq_nonneg _⟩ W
  have hyG := hY.memLp μ.toMeasure
  have hq := Recovery.Strong.Coupling.chain (W.property.comp_measurePreserving (r.mesh n))
    (hyG.comp_measurePreserving r.field) (hX.comp_measurePreserving r.field) (hX.comp_measurePreserving r.field)
  simp only [Function.comp_apply,sub_self,zero_pow (by decide : 2 ≠ 0),
    integral_zero,add_zero] at hq hn
  rw [Recovery.Strong.Extension.transport r.field hyG hX] at hq
  refine (hZ n).trans ?_
  unfold err at hi
  dsimp only [W,Function.comp_apply] at hi hq
  linarith only [hi,hq,hy',hn,hn',he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry
