module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Chain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Gain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Balance
import Mathlib.Tactic.Linarith

/-! The variational inequality of the perturbation. The relative entropies
of any vector with respect to the old and the perturbed vector differ by
the expectation of the perturbation, and the second one is nonnegative. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Complex Filter MeasureTheory Set
open Relative
open UniqueCFT.Modular
open UniqueCFT.Modular.Logarithm (hasDerivAt_motion)
open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped ComplexConjugate InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω ζ : E}

namespace Perturb.Twist

variable {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω} {V A W : ℂ → E →L[ℂ] E}
    (T : Twist h h' V A W)

include T

/-- The two relative entropies of a third vector. -/
theorem relative_chain (hn : ‖A (Real.pi * I) Ω‖ = 1) (r : Regular M Ω ζ) (hζ : ‖ζ‖ = 1)
    (hi : IntegrableOn (integrand (score M (expect ζ) (expect Ω))) (Ioi 0)) :
    relative M (expect ζ) (expect (A (Real.pi * I) Ω)) =
      relative M (expect ζ) (expect Ω) + 2 * Real.pi * (⟪ζ, V 0 ζ⟫_ℂ).re := by
  let S := slot E
  let ξ := A (Real.pi * I) Ω
  have r' : Regular M ξ ζ := ⟨T.regular.first,T.regular.first',r.last,r.last'⟩
  obtain ⟨c,hc,hd⟩ := T.dominated
  have hi' := integrable_of_dominated (ξ := ξ) hc hd hζ hn hi
  have h₂ := hasDerivAt_motion (S.space r) (S.put 0 1 ζ) ((S.integrable_swap r hζ).mp hi)
  have h₃ := hasDerivAt_motion (S.space r') (S.put 0 1 ζ) ((S.integrable_swap r' hζ).mp hi')
  rw [← S.relative_swap r hζ] at h₂
  rw [← S.relative_swap r' hζ] at h₃
  have e₂ : (fun t : ℝ => ⟪S.put 0 1 ζ, motion (S.space r) t (S.put 0 1 ζ)⟫_ℂ) =
      fun t => ⟪ζ, S.part r 0 1 t ζ⟫_ℂ := funext fun t => by
    change ⟪S.put 0 1 ζ, S.flow r t (S.put 0 1 ζ)⟫_ℂ = _
    rw [S.flow_put, S.put_inner, ite_eq_left ⟨rfl,rfl⟩]
  have e₃ : (fun t : ℝ => ⟪S.put 0 1 ζ, motion (S.space r') t (S.put 0 1 ζ)⟫_ℂ) =
      fun t : ℝ => ⟪ζ, A t (S.part r 0 1 t ζ)⟫_ℂ := funext fun t => by
    change ⟪S.put 0 1 ζ, S.flow r' t (S.put 0 1 ζ)⟫_ℂ = _
    rw [S.flow_put, S.put_inner, ite_eq_left ⟨rfl,rfl⟩, T.chain S r r']
  rw [e₂] at h₂
  rw [e₃] at h₃
  have h₁ : HasDerivAt (fun t : ℝ => ⟪ζ, A t ζ⟫_ℂ) (I * ((⟪ζ, V 0 ζ⟫_ℂ).re : ℂ)) 0 := by
    have hA := T.deriv 0
    rw [T.zero, one_mul] at hA
    have hA' := hA.scomp_of_eq (0:ℝ) (ofRealCLM.hasDerivAt (x := (0:ℝ))) (by simp)
    rw [ofRealCLM_apply, ofReal_one, one_smul] at hA'
    have hv := (((innerSL ℂ ζ).comp (ContinuousLinearMap.apply ℂ E ζ)).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) hA'
    refine hv.congr_deriv ?_
    change ⟪ζ, (I • V 0) ζ⟫_ℂ = _
    rw [smul_apply, inner_smul_right, ← T.expect_real ζ]
  have hz : (⟪ζ, ζ⟫_ℂ) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hζ]
    simp
  have hp₀ : S.part r 0 1 0 ζ = ζ := by
    have hf := S.flow_put r 0 1 0 ζ
    rw [show S.flow r 0 = 1 from unitary_zero _] at hf
    have ha := congrArg (ContinuousLinearMap.adjoint (S.put 0 1)) hf
    change ContinuousLinearMap.adjoint (S.put 0 1) (S.put 0 1 ζ) = _ at ha
    rw [S.take_put, S.take_put, ite_eq_left ⟨rfl,rfl⟩, ite_eq_left ⟨rfl,rfl⟩] at ha
    exact ha.symm
  have hb (t : ℝ) : ‖⟪ζ, A t (S.part r 0 1 t ζ)⟫_ℂ - ⟪ζ, A t ζ⟫_ℂ - ⟪ζ, S.part r 0 1 t ζ⟫_ℂ + 1‖ ≤
      (1 - (⟪ζ, A t ζ⟫_ℂ).re) + (1 - (⟪ζ, S.part r 0 1 t ζ⟫_ℂ).re) := by
    let p := S.part r 0 1 t ζ
    let v := W t ζ
    have hv (x : E) : ⟪v, x⟫_ℂ = ⟪ζ, A t x⟫_ℂ := by
      have hs := T.star_back t
      rw [conj_ofReal] at hs
      change ⟪W t ζ, x⟫_ℂ = _
      rw [← hs, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have hvn : ‖v‖ = 1 := by
      have h₀ := T.real_norm t v
      rw [← h₀]
      change ‖A t (W t ζ)‖ = 1
      rw [show A t (W t ζ) = ζ from DFunLike.congr_fun (T.right t) ζ, hζ]
    have h₄ := Slot.defect hζ hvn
    have h₅ := Slot.defect hζ (v := p) (by rw [S.part_norm r, hζ])
    rw [hv] at h₄
    rw [← inner_conj_symm, conj_re] at h₅
    have he : ⟪ζ, A t p⟫_ℂ - ⟪ζ, A t ζ⟫_ℂ - ⟪ζ, p⟫_ℂ + 1 = ⟪v - ζ, p - ζ⟫_ℂ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hv, hv, hz]
      ring
    change ‖⟪ζ, A t p⟫_ℂ - ⟪ζ, A t ζ⟫_ℂ - ⟪ζ, p⟫_ℂ + 1‖ ≤ _
    rw [he]
    refine (norm_inner_le_norm _ _).trans ?_
    linarith only [h₄,h₅,sq_nonneg (‖v - ζ‖ - ‖p - ζ‖)]
  have hd' := product_deriv (k := fun t : ℝ => ⟪ζ, A t (S.part r 0 1 t ζ)⟫_ℂ) h₁ h₂
    (by rw [I_mul_re, ofReal_im, neg_zero]) (by rw [I_mul_re, ofReal_im, neg_zero])
    (by rw [ofReal_zero, T.zero, one_apply_eq_self, hz]) (by rw [hp₀, hz]) hb
  have hu := h₃.unique hd'
  rw [← mul_add, ← ofReal_add] at hu
  have hr := ofReal_injective (mul_left_cancel₀ I_ne_zero hu)
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  rw [div_eq_iff hπ] at hr
  change relative M (expect ζ) (expect ξ) = _
  rw [hr]
  field_simp
  ring

/-- The variational inequality. -/
theorem gibbs (hn : ‖A (Real.pi * I) Ω‖ = 1) (r : Regular M Ω ζ) (hζ : ‖ζ‖ = 1)
    (hi : IntegrableOn (integrand (score M (expect ζ) (expect Ω))) (Ioi 0)) :
    -(2 * Real.pi * (⟪ζ, V 0 ζ⟫_ℂ).re) ≤ relative M (expect ζ) (expect Ω) := by
  have hc := T.relative_chain hn r hζ hi
  have hp := relative_nonneg M (ψ := ζ) hζ hn
  linarith only [hc,hp]

end Perturb.Twist
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
