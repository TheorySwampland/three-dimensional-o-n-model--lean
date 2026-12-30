module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Stage
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sign
import Mathlib.Tactic.Ring

/-! The dilation, the conjugate heat and the radial contraction keep the nonnegative
vectors. Each inversion is a change of sign times an operator that keeps the cone, and
the signs commute with the dilation and with the heat. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Geometry.Wedge (Flow Motion conjugate mem_conjugate conjugate_commutant)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Planar.Recovery.Plane.Arm.Product (cut)
open Real (exp log)
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}

namespace Stage

variable (S : Stage M D P Ω J C l p)

private theorem conj_twice (u : Motion H) (A : H →L[ℂ] H) : u.conjStarAlgEquiv.symm (u.conjStarAlgEquiv A) = A :=
  u.conjStarAlgEquiv.symm_apply_apply A

include S

private theorem moved (t : ℝ) {r : ℝ} (hr : 0 < r) {A : H →L[ℂ] H} (hA : A ∈ M (disc r)) :
    (l t).conjStarAlgEquiv A ∈ M (disc (exp t * r)) := by
  rw [← S.dilate t r hr, mem_conjugate, conj_twice]
  exact hA

private theorem moved_out (t : ℝ) {r : ℝ} (hr : 0 < r) {A : H →L[ℂ] H} (hA : A ∈ (M (disc r)).commutant) :
    (l t).conjStarAlgEquiv A ∈ (M (disc (exp t * r))).commutant := by
  rw [← S.dilate t r hr, conjugate_commutant, mem_conjugate, conj_twice]
  exact hA

private theorem push_scale (t : ℝ) (A : H →L[ℂ] H) :
    J.push ((l t).conjStarAlgEquiv A) = (l (-t)).conjStarAlgEquiv (J.push A) := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  change J.act (l t (A ((l t).symm (J.act x)))) = l (-t) (J.act (A (J.act ((l (-t)).symm x))))
  rw [S.flip_scale, flow_symm, flow_symm, S.flip_scale, neg_neg]

private theorem flip_out {r : ℝ} (hr : 0 < r) {A : H →L[ℂ] H} (hA : A ∈ M (disc r)) :
    J.push A ∈ (M (disc r⁻¹)).commutant := by
  have h := S.moved (-log r) hr hA
  rw [Real.exp_neg, Real.exp_log hr, inv_mul_cancel₀ hr.ne'] at h
  have h' := S.moved_out (-log r) one_pos (S.inside ▸ J.push_mem_image h)
  rw [S.push_scale, neg_neg, Real.exp_neg, Real.exp_log hr, mul_one] at h'
  rwa [flow_back] at h'

private theorem flip_in {r : ℝ} (hr : 0 < r) {A : H →L[ℂ] H} (hA : A ∈ (M (disc r)).commutant) :
    J.push A ∈ M (disc r⁻¹) := by
  have h := S.moved_out (-log r) hr hA
  rw [Real.exp_neg, Real.exp_log hr, inv_mul_cancel₀ hr.ne', ← S.inside] at h
  have h' := S.moved (-log r) one_pos (Conjugation.mem_image J |>.mp h)
  rw [S.push_scale, neg_neg, Real.exp_neg, Real.exp_log hr, mul_one] at h'
  rwa [flow_back] at h'

theorem turns (g : Geometric D J C l) (κ : ℝ) : Turns (rescale (exp κ) M) D P (flipped J C l κ) := by
  have hc {r : ℝ} (hr : 0 < r) {A : H →L[ℂ] H} (hA : A ∈ M (disc r)) : C.push A ∈ M (disc r) := by
    rw [← S.past r hr] at hA
    exact hA
  have hc' {r : ℝ} (hr : 0 < r) {A : H →L[ℂ] H} (hA : A ∈ (M (disc r)).commutant) :
      C.push A ∈ (M (disc r)).commutant := by
    refine VonNeumannAlgebra.mem_commutant_iff.mpr fun B hB => ?_
    have h := C.push_commute (VonNeumannAlgebra.mem_commutant_iff.mp hA _ (hc hr hB))
    rwa [C.push_twice] at h
  have he (ρ : ℝ) : exp (2 * κ) * (exp κ * ρ)⁻¹ = exp κ * ρ⁻¹ := by
    rw [show 2 * κ = κ + κ by ring, Real.exp_add, mul_inv, mul_assoc, mul_inv_cancel_left₀ (Real.exp_pos κ).ne']
  refine ⟨S.flipped_square κ, S.flipped_adjoint κ, fun A hA => ?_, fun x hx y hy => ?_, fun ρ hρ A hA => ?_,
    fun ρ hρ A hA => ?_⟩
  · rw [S.flipped_conjugate]
    exact g.scale _ _ (g.flip _ hA)
  · refine Complex.conj_eq_iff_im.mp ?_
    have h : C.act (flipped J C l κ y) = flipped J C l κ y := by
      rw [flipped_apply, S.commute_scale, S.commute_flip]
      simp only [S.real y hy]
    calc
      _ = ⟪flipped J C l κ y, x⟫_ℂ := inner_conj_symm _ _
      _ = ⟪C.act (flipped J C l κ y), C.act x⟫_ℂ := by rw [h, S.real x hx]
      _ = _ := C.inner_eq _ _
  · rw [rescale_disc (Real.exp_pos κ)] at hA ⊢
    have hr := mul_pos (Real.exp_pos κ) hρ
    rw [S.flipped_conjugate, ← he]
    exact S.moved_out _ (inv_pos.mpr hr) (S.flip_out hr (hc hr hA))
  · rw [rescale_disc (Real.exp_pos κ)] at hA ⊢
    have hr := mul_pos (Real.exp_pos κ) hρ
    rw [S.flipped_conjugate, ← he]
    exact S.moved _ (inv_pos.mpr hr) (S.flip_in hr (hc' hr hA))

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
