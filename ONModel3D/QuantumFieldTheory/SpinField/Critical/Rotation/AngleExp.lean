module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.AngleBand
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue

/-! Solve the bounded angular equation on the real interval, then
continue by the operator exponential. Its imaginary factor is unitary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open NormedSpace Set
open scoped Topology

namespace AngleGram

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : H →L[ℂ] H} {V : ℝ → H} {r : ℝ}

local instance ratAlg : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ _

theorem exp_real (hr : 0 < r)
    (hv : ∀ a ∈ Ioo (-r) r, HasDerivAt V (B (V a)) a) {t : ℝ} (ht : t ∈ Ioo (-r) r) :
    exp ((t : ℂ) • B) (V 0) = V t := by
  let F (a : ℝ) := exp (a • (-B)) (V a)
  have hd (a : ℝ) (ha : a ∈ Ioo (-r) r) : HasDerivAt F 0 a := by
    let L := ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ
    have hd' := (L.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_exp_smul_const (-B) a)).clm_apply
      (hv a ha)
    convert hd' using 1
    · rfl
    change 0 = exp (a • (-B)) ((-B) (V a)) + exp (a • (-B)) (B (V a))
    simp
  have h0 : (0:ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
  have he : F t = V 0 := isOpen_Ioo.eqOn_of_deriv_eq (g := fun _ => V 0)
    isPreconnected_Ioo (fun a ha => (hd a ha).differentiableAt.differentiableWithinAt)
    (differentiableOn_const _) (fun a ha => (hd a ha).deriv.trans (hasDerivAt_const a _).deriv.symm)
    h0 (by simp [F,exp_zero]) ht
  rw [← he,Complex.coe_smul]
  change (exp (t • B) * exp (t • (-B))) (V t) = _
  rw [smul_neg,← exp_add_of_commute (Commute.refl _).neg_right,add_neg_cancel,exp_zero]
  rfl

theorem exp_norm (hB : IsSelfAdjoint B) (v : H) (z : ℂ) :
    ‖exp (z • B) v‖ = ‖exp ((z.re:ℂ) • B) v‖ := by
  have hu : exp (((z.im:ℂ)*Complex.I) • B) ∈ unitary (H →L[ℂ] H) := by
    apply exp_mem_unitary_of_mem_skewAdjoint
    rw [skewAdjoint.mem_iff,star_smul,hB.star_eq]
    rw [Complex.star_def,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,neg_smul]
  have he : z • B = ((z.im:ℂ)*Complex.I) • B + (z.re:ℂ) • B := by
    rw [← add_smul,add_comm,Complex.re_add_im]
  rw [he,exp_add_of_commute (((Commute.refl B).smul_left _).smul_right _)]
  exact ContinuousLinearMap.norm_map_of_mem_unitary hu _

variable {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)

def bandCurve (V : ℝ → H) (m : ℕ) (z : ℂ) : H :=
  exp (z • bounded hA m) (project hA m (V 0))

theorem bandCurve_diff (V : ℝ → H) (m : ℕ) : Differentiable ℂ (bandCurve hA V m) :=
  fun z => (hasDerivAt_exp_smul_const (bounded hA m) z).differentiableAt.clm_apply
    (differentiableAt_const _)

theorem bandCurve_real (hc : ContinuousOn V (Ioo (-r) r)) (hr : 0 < r)
    (hg : ∀ a ∈ Ioo (-r) r, (∫ t in (0:ℝ)..a, V t,V a - V 0) ∈ A.graph)
    (m : ℕ) {t : ℝ} (ht : t ∈ Ioo (-r) r) :
    bandCurve hA V m t = project hA m (V t) :=
  exp_real hr (fun _ h => band_deriv hA hc hr hg m h) ht

theorem bandCurve_norm (V : ℝ → H) (m : ℕ) (z : ℂ) :
    ‖bandCurve hA V m z‖ = ‖bandCurve hA V m z.re‖ :=
  exp_norm (bounded_self hA m) _ _

end AngleGram

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
