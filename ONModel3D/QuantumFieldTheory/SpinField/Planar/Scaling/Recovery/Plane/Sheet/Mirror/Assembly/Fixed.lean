module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Dagger

/-! Reflection witnesses for fixed-support whole-plane operators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror

open Filter MeasureTheory UniqueCFT.Entropy
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Plane (Bit block mem_block place)
open Scaling.Equator.Plane.Bridge (Row Config area)
open NonGaussian (betaChi)
open scoped Topology Matrix.Norms.L2Operator

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

namespace MatrixAction

attribute [local irreducible] action

set_option maxHeartbeats 900000 in
theorem digit_eq_action (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ) :
    Edge.digit hν s M = action hν M :=
  action_unique hν M (Edge.digit hν s M) (Edge.digit_strong hν s M)

set_option maxHeartbeats 900000 in
theorem action_smul {s : Finset Bit} (z : ℂ) (M : Matrix (Row s) (Row s) ℂ) :
    action hν (z • M) = z • action hν M := by
  symm
  refine action_unique hν (z • M) (z • action hν M) fun l v => ?_
  have ht := (action_limit hν M l v).const_mul ‖z‖
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [Edge.Coarse.eventually_total hν l s] with p hp
  have hw : Edge.Coarse.act s (z • M) p = z • Edge.Coarse.act s M p := by
    simp only [Edge.Coarse.act_of_subset _ hp, ← Edge.regionHom_apply, map_smul]
  simp only [hw, smul_apply, map_smul, ← smul_sub, norm_smul]

end MatrixAction

namespace Assembly

open MatrixAction (digit_eq_action action_smul)
open Plane (Whole)

attribute [local irreducible] MatrixAction.action

set_option maxHeartbeats 900000 in
/-- The fixed-support operator, divided by its positive matrix bound,
admits a reflected contraction across the displaced mirror. -/
def tested_fixed {B : Finset Sweep.Site} {K : ℝ} {T : Whole ν →L[ℂ] Whole ν}
    (hT : Edge.Fixed hν B K T) (hK : 0 < K) (b : Bool) {j : Fin 3} (hj : j ≠ 0) (m : ℤ)
    (h : ∀ x ∈ B, if b then m + 1 ≤ place x j else place x j ≤ m - 1) :
    Time.Tested hν b j m ((K : ℂ)⁻¹ • T) := by
  let d : ℕ := hT.choose
  let M : Matrix (Row (block d B)) (Row (block d B)) ℂ := hT.choose_spec.choose
  have hM : ‖M‖ ≤ K ∧ Edge.digit hν (block d B) M = T := hT.choose_spec.choose_spec
  have hc : ‖(K : ℂ)⁻¹ • M‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK]
    exact (mul_le_mul_of_nonneg_left hM.1 (inv_nonneg.mpr hK.le)).trans_eq
      (inv_mul_cancel₀ hK.ne')
  have hside : ∀ u ∈ area (block d B), if b then m + 1 ≤ u j else u j ≤ m - 1 := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    exact h i.1 (mem_block.mp hi).1
  rw [← hM.2, digit_eq_action, ← action_smul]
  exact tested hν _ hc b hj m hside

/-- The adjoint of a normalized fixed-support operator admits the same
reflection test on its original side of the mirror. -/
def tested_fixed_star {B : Finset Sweep.Site} {K : ℝ} {T : Whole ν →L[ℂ] Whole ν}
    (hT : Edge.Fixed hν B K T) (hK : 0 < K) (b : Bool) {j : Fin 3} (hj : j ≠ 0) (m : ℤ)
    (h : ∀ x ∈ B, if b then m + 1 ≤ place x j else place x j ≤ m - 1) :
    Time.Tested hν b j m (star ((K : ℂ)⁻¹ • T)) := by
  have hstar : Edge.Fixed hν B K (star T) := by
    obtain ⟨d, M, hM, rfl⟩ := hT
    exact ⟨d, star M, (norm_star M).trans_le hM, Edge.digit_star hν _ M⟩
  have hc : star ((K : ℂ)⁻¹) = (K : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  rw [star_smul, hc]
  exact tested_fixed hν hstar hK b hj m h

/-- The identity has a tested block with empty spatial support. -/
def tested_one (b : Bool) {j : Fin 3} (hj : j ≠ 0) (m : ℤ) :
    Time.Tested hν b j m (1 : Whole ν →L[ℂ] Whole ν) := by
  have hone : Edge.Fixed hν ∅ 1 (1 : Whole ν →L[ℂ] Whole ν) := by
    refine ⟨0, 1, ?_, ?_⟩
    · exact norm_one.le
    · exact Edge.digit_one hν _
  simpa only [Complex.ofReal_one, inv_one, one_smul] using
    tested_fixed hν hone zero_lt_one b hj m (by simp)

end Assembly

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror
end
