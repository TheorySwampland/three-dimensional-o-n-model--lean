module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Carry.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Value
import Mathlib.Tactic.Ring

/-! A bounded probe can be moved into the original chart before taking the response. Its quarter error and the discrepancy of the survey enter in separate terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy

open Filter Set
open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant)
open Cap.Local (response)
open scoped Topology InnerProductSpace ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : VonNeumannAlgebra H} {Ω x y z ξ q₀ : H} {U V : Motion H}
    {F : H → ℝ} {c d e f : ℝ} {K : Submodule ℂ H}
    {u : Cyclic A Ω} {v : Cyclic A.commutant Ω}
    {i : Cyclic B Ω} {i' : Cyclic B.commutant Ω}


omit [CompleteSpace H] in
theorem compare [K.HasOrthogonalProjection] (hξ : ξ ∈ K)
    (h : K.starProjection (V.symm (z+y)) = x)
    (hz : ‖z‖ ≤ c) (hy : ‖y‖ ≤ d) (ha : ‖ξ‖ ≤ e) (hq : ‖q₀-ξ‖ ≤ f) :
    ‖⟪z,V q₀⟫_ℂ - ⟪x,ξ⟫_ℂ‖ ≤ c*f + d*e := by
  have he : ⟪x,ξ⟫_ℂ = ⟪z+y,V ξ⟫_ℂ := by
    rw [← h,Quest.tested hξ,← V.inner_map_map,V.apply_symm_apply]
  have hi : ⟪z,V q₀⟫_ℂ - ⟪x,ξ⟫_ℂ = ⟪z,V (q₀-ξ)⟫_ℂ - ⟪y,V ξ⟫_ℂ := by
    rw [he,inner_add_left,map_sub,inner_sub_right]
    ring
  rw [hi]
  refine (norm_sub_le ..).trans (add_le_add ((norm_inner_le_norm ..).trans ?_)
    ((norm_inner_le_norm ..).trans ?_))
  · rw [V.norm_map]
    exact mul_le_mul hz hq (norm_nonneg _) ((norm_nonneg _).trans hz)
  rw [V.norm_map]
  exact mul_le_mul hy ha (norm_nonneg _) ((norm_nonneg _).trans hy)

theorem respond (u : Cyclic A Ω) (v : Cyclic A.commutant Ω)
    (hv : V Ω = Ω) (he : conjugate V A = B.commutant)
    (h : ∀ Y : Row.self B.commutant, (response F Ω (Y.val Ω) : ℂ) = ⟪z,Row.opposite i i' Y⟫_ℂ)
    (X : Row.self A) :
    (response F Ω (V (X.val Ω)) : ℂ) = ⟪z,V (Row.quarter u v X)⟫_ℂ := by
  have hj : Cyclic B.commutant.commutant Ω := by
    rw [VonNeumannAlgebra.commutant_commutant]
    exact i
  have ha : (Carry.move he X).val Ω = V (X.val Ω) := by
    change V.conjStarAlgEquiv X.val Ω = _
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,V.symm_apply_eq.mpr hv.symm]
  rw [Carry.move_quarter u v i' hj he hv,← ha]
  exact h _

theorem respond_opposite (u : Cyclic A Ω) (v : Cyclic A.commutant Ω)
    (hv : V Ω = Ω) (he : conjugate V A = B)
    (h : ∀ Y : Row.self B.commutant, (response F Ω (Y.val Ω) : ℂ) = ⟪z,Row.opposite i i' Y⟫_ℂ)
    (X : Row.self A.commutant) :
    (response F Ω (V (X.val Ω)) : ℂ) = ⟪z,V (Row.opposite u v X)⟫_ℂ :=
  respond v (by rwa [VonNeumannAlgebra.commutant_commutant]) hv
    (by rw [← conjugate_commutant,he]) h X

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy
end
