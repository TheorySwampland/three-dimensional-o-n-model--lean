module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Prepare.Sum

/-! Conjugate the actual self-adjoint operator. This provides the exact vector in the required commutant without changing its norm bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central

open Filter Real UniqueCFT.Modular
open Refined.Blend (loss loss_pos Affine Polynomial)
open Cap.Local (response)
open Complex (I)
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x z y : H} {F : H → ℝ} {A P k : ℝ} {m : ℕ}
    {Y W : H →L[ℂ] H}

open Thermal.Dose.Transport.Physical (disc)
open Boost.Collar (gap)
open Set

variable {N : Set ℂ → VonNeumannAlgebra H} {S : StandardSubspace H}
    {a : ℝ → ℂ} {D E L ε : ℝ} {X : Row.self (N (disc 1))}
    {Y₀ : Row.self (N (disc 1)).commutant}

open UniqueCFT.Geometry.Wedge (Motion)

variable {B : VonNeumannAlgebra H} {V : Motion H} {T : Row.self B}

theorem evaluate (hV : V Ω = Ω)
    (hm : V.conjStarAlgEquiv T.val ∈ M.commutant)
    (hn : ‖T‖ ≤ exp (L^2/4))
    (ht : ∀ W ∈ M.commutant, star W = W → ‖W‖ ≤ exp (L^2/4) →
      ‖⟪W Ω,x⟫_ℂ - (response F Ω (W Ω) : ℂ)‖ ≤ D)
    {b : ℂ} (he : ‖(response F Ω (V (T.val Ω)) : ℂ) - b‖ ≤ ε) :
    ‖⟪V (T.val Ω),x⟫_ℂ - b‖ ≤ D+ε := by
  let W : Row.self M.commutant := ⟨_,hm,by rw [← map_star,T.property.2]⟩
  have hw : W.val Ω = V (T.val Ω) := by
    change V.conjStarAlgEquiv T.val Ω = _
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      show V.symm Ω = Ω by rw [LinearIsometryEquiv.symm_apply_eq,hV]]
  have hh : ‖W.val‖ ≤ ‖T‖ := Prepare.conjugate_le V T.val
  have ht' := ht W.val W.property.1 W.property.2 (hh.trans hn)
  rw [hw] at ht'
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ht' he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central
end
