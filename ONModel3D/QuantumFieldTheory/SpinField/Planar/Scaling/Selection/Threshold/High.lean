module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Fiber
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! When all nonmagnetic bottoms are above three, physical band
comparison alone suffices. It requires no information about the
symmetries distinguishing the moving nonmagnetic charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold

open Filter Set Metric
open scoped Topology

/-- A local comparison of bounded physical bands. It need only
approximately intertwine the heat operators and carry invariant unit
vectors close to the invariant space of the reference law. -/
structure PhysicalMap (P Q : Fiber) (M η : ℝ) where
  move : Q.E →ₗ[ℝ] P.E
  maps : ∀ x ∈ band Q.heat M, move x ∈ band P.heat M
  norm : ∀ x ∈ band Q.heat M, ‖move x‖ = ‖x‖
  heat : ∀ x ∈ band Q.heat M, ‖x‖ = 1 →
    ‖P.heat (move x) - move (Q.heat x)‖ ≤ η
  invariant : ∀ x ∈ band Q.heat M, ‖x‖ = 1 → x ∈ Q.invariant →
    infDist (move x) P.invariant ≤ η

/-- No transport of individual labels, magnetic spaces or cones. -/
def Physical {X : Type*} [TopologicalSpace X] (F : X → Fiber) : Prop :=
  ∀ p : X, ∃ M ≥ (3 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ q in 𝓝 p,
    Nonempty (PhysicalMap (F p) (F q) M η)

namespace Fiber

variable (P : Fiber)

theorem cubic_of_high (h : ∀ d ∈ P.bottoms, 3 < d) {x : P.E}
    (hi : x ∈ P.invariant) (he : x ∈ level P.heat 3) : x ∈ P.cubic := by
  refine ⟨⟨P.mem_magnetic.mpr fun χ => ?_, hi⟩, he⟩
  exact Classical.byContradiction fun hχ => (h _ ⟨χ, rfl⟩).not_ge (P.bottom_le he hχ)

private def residual (x : P.E) : ℝ :=
  ‖P.heat x - Real.exp (-3) • x‖ + infDist x P.invariant +
    ‖P.cubic.orthogonalProjectionOnto x‖

private theorem residual_pos (h : ∀ d ∈ P.bottoms, 3 < d) {x : P.E} (hx : ‖x‖ = 1) :
    0 < P.residual x := by
  by_contra! hn
  unfold residual at hn
  have h₁ := norm_nonneg (P.heat x - Real.exp (-3) • x)
  have h₂ : 0 ≤ infDist x P.invariant := infDist_nonneg
  have h₃ := norm_nonneg (P.cubic.orthogonalProjectionOnto x)
  have he : x ∈ level P.heat 3 := by
    apply Module.End.mem_eigenspace_iff.mpr
    change P.heat x = Real.exp (-3) • x
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [hn, h₂, h₃]))
  have hi := (P.invariant_closed.mem_iff_infDist_zero
    ⟨0, P.invariant.zero_mem⟩ (x := x)).mpr (by linarith only [hn, h₁, h₂, h₃])
  have hz : P.cubic.orthogonalProjectionOnto x = 0 :=
    norm_le_zero_iff.mp (by linarith only [hn, h₁, h₂])
  let y : P.cubic := ⟨x, P.cubic_of_high h hi he⟩
  have hy : y = 0 := (P.cubic.orthogonalProjectionOnto_mem_subspace_eq_self y).symm.trans hz
  have hzero : x = 0 := congrArg Subtype.val hy
  exact one_ne_zero (hx.symm.trans (norm_eq_zero.mpr hzero))

/-- On a fixed finite band, an approximately invariant unit vector
near the correct heat eigenvalue has nonzero magnetic projection. -/
theorem projection_threshold (h : ∀ d ∈ P.bottoms, 3 < d) (M : ℝ) :
    ∃ η > (0 : ℝ), ∀ x ∈ band P.heat M, ‖x‖ = 1 →
      ‖P.heat x - Real.exp (-3) • x‖ ≤ η → infDist x P.invariant ≤ η →
      P.cubic.orthogonalProjectionOnto x ≠ 0 := by
  let B := band P.heat M
  let : ProperSpace B := FiniteDimensional.proper_real B
  have hc : Continuous (fun v : B => P.residual v) :=
    ((((P.heat.continuous.comp continuous_subtypeVal).sub
      (continuous_const.smul continuous_subtypeVal)).norm.add
      ((continuous_infDist_pt _).comp continuous_subtypeVal)).add
      (P.cubic.orthogonalProjectionOnto.continuous.comp continuous_subtypeVal).norm)
  by_cases hn : (sphere (0 : B) 1).Nonempty
  · obtain ⟨v, hv, hmin⟩ := (isCompact_sphere (0 : B) 1).exists_isMinOn hn hc.continuousOn
    have hp := P.residual_pos h (x := v) ((dist_zero_right v).symm.trans hv)
    refine ⟨P.residual v / 3, by linarith only [hp], fun x hx hu he hi hz => ?_⟩
    have hle : P.residual v ≤ P.residual x :=
      hmin (show (⟨x, hx⟩ : B) ∈ sphere (0 : B) 1 from mem_sphere_zero_iff_norm.mpr hu)
    change P.residual v ≤ ‖P.heat x - Real.exp (-3) • x‖ + infDist x P.invariant +
      ‖P.cubic.orthogonalProjectionOnto x‖ at hle
    rw [hz, norm_zero] at hle
    linarith only [hp, hle, he, hi]
  · exact ⟨1, zero_lt_one, fun x hx hu =>
      (hn ⟨⟨x, hx⟩, mem_sphere_zero_iff_norm.mpr hu⟩).elim⟩

end Fiber

/-- Projection is injective on the transported moving cubic space.
The lower energy rank hypothesis of the general selection theorem
is unnecessary once the nonmagnetic bottom bound is strict. -/
theorem Physical.multiplicity_le {X : Type*} [TopologicalSpace X] {F : X → Fiber}
    (h : Physical F) {p : X} (hh : ∀ d ∈ (F p).bottoms, 3 < d) :
    ∀ᶠ q in 𝓝 p, (F q).multiplicity ≤ (F p).multiplicity := by
  obtain ⟨M, hM, hmap⟩ := h p
  obtain ⟨η, hη, htest⟩ := (F p).projection_threshold hh M
  filter_upwards [hmap η hη] with q hq
  obtain ⟨U⟩ := hq
  let A : (F q).cubic →ₗ[ℝ] (F p).cubic :=
    (F p).cubic.orthogonalProjectionOnto.toLinearMap.comp (U.move.comp (F q).cubic.subtype)
  apply LinearMap.finrank_le_finrank_of_injective (f := A)
  apply (injective_iff_map_eq_zero A).mpr
  intro x hx
  by_contra hne
  let y := NormedSpace.normalize x
  have hy : ‖y.val‖ = 1 := show ‖y‖ = 1 from NormedSpace.norm_normalize hne
  have hb : y.val ∈ band (F q).heat M := level_le_band hM y.property.2
  have he : (F q).heat y = Real.exp (-3) • y.val :=
    Module.End.mem_eigenspace_iff.mp y.property.2
  have ht := U.heat _ hb hy
  rw [he, map_smul] at ht
  have hz : A y = 0 := by
    rw [show y = ‖x‖⁻¹ • x from rfl, map_smul, hx, smul_zero]
  exact htest _ (U.maps _ hb) ((U.norm _ hb).trans hy) ht
    (U.invariant _ hb hy y.property.1.2) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold
