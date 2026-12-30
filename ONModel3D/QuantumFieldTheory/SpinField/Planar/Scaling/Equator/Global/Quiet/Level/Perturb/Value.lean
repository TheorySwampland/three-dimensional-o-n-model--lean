module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Score
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Balance
import UniqueCFT.Analysis.Modular.Logarithm.Derivative
import UniqueCFT.Analysis.Modular.Logarithm.Domain
import Mathlib.Tactic.Linarith

/-! The relative entropy of the perturbed vector with respect to the old
one, and in the other order. Both are expectations of the perturbation,
because the two relative modular groups are known explicitly. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Complex Filter MeasureTheory Set
open UniqueCFT.Modular
open UniqueCFT.Modular.Logarithm (gap entropy hasDerivAt_motion integrable_gap_of_derivative)
open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped Topology InnerProductSpace

variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra E} {Ω ψ : E}

namespace Relative

theorem Regular.swap (r : Regular M ψ Ω) : Regular M Ω ψ := ⟨r.last,r.last',r.first,r.first'⟩

namespace Slot

/-- Both indices exchanged. -/
@[expose] def swap (S : Slot E K) : Slot E K where
  put i k := S.put (1-i) (1-k)
  take_put i k j l x := by
    rw [S.take_put]
    congr 1
    fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;> simp
  total z := by
    have h := S.total z
    simp only [Fin.sum_univ_two] at h ⊢
    simp only [Fin.isValue, sub_zero, sub_self]
    refine Eq.trans ?_ h
    abel

variable (S : Slot E K)

theorem swap_right (k l : Fin 2) (Y : E →L[ℂ] E) : S.swap.right k l Y = S.right (1-k) (1-l) Y := by
  simp only [right, swap, Fin.sum_univ_two, Fin.isValue, sub_zero, sub_self]
  exact add_comm _ _

theorem swap_rows (M : VonNeumannAlgebra E) : S.swap.rows M = S.rows M := by
  ext T
  rw [S.swap.mem_rows, S.mem_rows]
  constructor
  · intro h k l Y hY
    have hh := h (1-k) (1-l) Y hY
    rwa [S.swap_right, sub_sub_cancel, sub_sub_cancel] at hh
  · intro h k l Y hY
    rw [S.swap_right]
    exact h _ _ Y hY

theorem swap_pair (ψ Ω : E) : S.swap.pair Ω ψ = S.pair ψ Ω := by
  simp only [pair, swap, Fin.isValue, sub_zero, sub_self]
  exact add_comm _ _

theorem swap_space (r : Regular M ψ Ω) : S.swap.space r.swap = S.space r := by
  refine StandardSubspace.ext ?_
  change localSpace (S.swap.rows M) (S.swap.pair Ω ψ) = localSpace (S.rows M) (S.pair ψ Ω)
  rw [S.swap_rows, S.swap_pair]

/-- The relative entropy in the other order is read in the other copy. -/
theorem relative_swap (r : Regular M ψ Ω) (hΩ : ‖Ω‖ = 1) :
    relative M (expect Ω) (expect ψ) = entropy (S.space r) (S.put 0 1 Ω) := by
  rw [S.swap.relative_eq r.swap hΩ, S.swap_space r]
  rfl

theorem integrable_swap (r : Regular M ψ Ω) (hΩ : ‖Ω‖ = 1) :
    IntegrableOn (integrand (score M (expect Ω) (expect ψ))) (Ioi 0) ↔
      IntegrableOn (gap (S.space r) (S.put 0 1 Ω)) (Ioi 0) := by
  rw [S.swap.integrable_iff r.swap hΩ, S.swap_space r]
  rfl

/-- The first copy carries the modular group of the first vector. -/
theorem part_zero (r : Regular M ψ Ω) (t : ℝ) (x : E) :
    S.part r 0 0 t x = motion (standard r.first r.first') t x := by
  have hl := S.swap.part_last r.swap t x
  have hs : S.swap.part r.swap 1 1 t x = S.part r 0 0 t x := by
    unfold part flow
    rw [S.swap_space r]
    rfl
  rwa [hs] at hl

end Slot
end Relative

/-- The entropy of a vector whose modular orbit is differentiable. -/
theorem entropy_of_deriv (P : StandardSubspace E) {x D : E} {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ => motion P t x) D 0) (he : ⟪x, D⟫_ℂ = I * d) :
    IntegrableOn (gap P x) (Ioi 0) ∧ entropy P x = 2 * Real.pi * d := by
  have hi := integrable_gap_of_derivative hd
  have h₁ : HasDerivAt (fun t : ℝ => ⟪x, motion P t x⟫_ℂ) ⟪x, D⟫_ℂ 0 :=
    ((innerSL ℂ x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
  have hu := h₁.unique (hasDerivAt_motion P x hi)
  rw [he] at hu
  have hr := ofReal_injective (mul_left_cancel₀ I_ne_zero hu)
  refine ⟨hi,?_⟩
  rw [hr]
  field_simp

private theorem real_deriv {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] {F : ℂ → B} {D : B}
    (hF : HasDerivAt F D 0) : HasDerivAt (fun t : ℝ => F t) D 0 := by
  have hc := hF.scomp_of_eq (0:ℝ) (ofRealCLM.hasDerivAt (x := (0:ℝ))) (by simp)
  rw [ofRealCLM_apply, ofReal_one, one_smul] at hc
  exact hc

namespace Perturb.Twist

open Relative

variable {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω} {V A W : ℂ → E →L[ℂ] E}
    (T : Twist h h' V A W)

include T

/-- The perturbation is self-adjoint, so its expectations are real. -/
theorem expect_real (x : E) : ⟪x, V 0 x⟫_ℂ = ((⟪x, V 0 x⟫_ℂ).re : ℂ) := by
  have hs : star (V 0) = V 0 := by
    have hz := T.self 0
    rwa [map_zero] at hz
  have hi : (starRingEnd ℂ) ⟪x, V 0 x⟫_ℂ = ⟪x, V 0 x⟫_ℂ := by
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, hs]
  exact (conj_eq_iff_re.mp hi).symm

/-- The perturbed vector in the copy below its own one. -/
theorem flow_below (S : Slot E K) (t : ℝ) :
    S.part T.regular 1 0 t (A (Real.pi * I) Ω) = W t (A (Real.pi * I) Ω) := by
  obtain ⟨w,_,hw⟩ := S.exists_cocycle T.regular t
  have he (x : E) : w x = A t x := by
    have h₁ := hw 1 (motion (standard h h') (-t) x)
    rw [T.flow_first S, S.part_last T.regular] at h₁
    change A t (motion (standard h h') t (motion (standard h h') (-t) x)) =
      w (motion (standard h h') t (motion (standard h h') (-t) x)) at h₁
    rw [← motion_add, add_neg_cancel, motion_zero] at h₁
    exact h₁.symm
  have h₀ := hw 0 (A (Real.pi * I) Ω)
  rw [S.part_first T.regular, he] at h₀
  refine Eq.trans ?_ (congrArg (W t) h₀).symm
  exact (DFunLike.congr_fun (T.left t) _).symm

/-- Relative entropy of the perturbed vector. -/
theorem relative_first (hn : ‖A (Real.pi * I) Ω‖ = 1) :
    IntegrableOn (integrand (score M (expect (A (Real.pi * I) Ω)) (expect Ω))) (Ioi 0) ∧
      relative M (expect (A (Real.pi * I) Ω)) (expect Ω) =
        -(2 * Real.pi * (⟪A (Real.pi * I) Ω, V 0 (A (Real.pi * I) Ω)⟫_ℂ).re) := by
  let S := slot E
  let ξ := A (Real.pi * I) Ω
  have hd : HasDerivAt (fun t : ℝ => motion (S.space T.regular) t (S.put 1 0 ξ))
      (S.put 1 0 (-(I • V 0 ξ))) 0 := by
    have hW := real_deriv (T.back 0)
    rw [T.back_zero, mul_one] at hW
    have hv : HasDerivAt (fun t : ℝ => S.put 1 0 (W t ξ)) (S.put 1 0 ((-(I • V 0)) ξ)) 0 :=
      (((S.put 1 0).comp (ContinuousLinearMap.apply ℂ E ξ)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
        (0:ℝ) hW
    refine hv.congr_of_eventuallyEq (.of_forall fun t => ?_)
    change S.flow T.regular t (S.put 1 0 ξ) = _
    rw [S.flow_put, T.flow_below S]
  obtain ⟨hi,he⟩ := entropy_of_deriv (S.space T.regular) hd (d := -(⟪ξ, V 0 ξ⟫_ℂ).re) (by
    rw [S.put_inner, ite_eq_left ⟨rfl,rfl⟩, inner_neg_right, inner_smul_right, T.expect_real ξ]
    simp only [ofReal_re, ofReal_neg, mul_neg])
  refine ⟨(S.integrable_iff T.regular hn).mpr hi,?_⟩
  rw [S.relative_eq T.regular hn, he]
  ring

/-- Relative entropy in the other order. -/
theorem relative_last (hΩ : ‖Ω‖ = 1) :
    IntegrableOn (integrand (score M (expect Ω) (expect (A (Real.pi * I) Ω)))) (Ioi 0) ∧
      relative M (expect Ω) (expect (A (Real.pi * I) Ω)) =
        2 * Real.pi * (⟪Ω, V 0 Ω⟫_ℂ).re := by
  let S := slot E
  have hd : HasDerivAt (fun t : ℝ => motion (S.space T.regular) t (S.put 0 1 Ω))
      (S.put 0 1 (I • V 0 Ω)) 0 := by
    have hA := real_deriv (T.deriv 0)
    rw [T.zero, one_mul] at hA
    have hv : HasDerivAt (fun t : ℝ => S.put 0 1 (A t Ω)) (S.put 0 1 ((I • V 0) Ω)) 0 :=
      (((S.put 0 1).comp (ContinuousLinearMap.apply ℂ E Ω)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
        (0:ℝ) hA
    refine hv.congr_of_eventuallyEq (.of_forall fun t => ?_)
    change S.flow T.regular t (S.put 0 1 Ω) = _
    rw [S.flow_put, T.flow_first S, show motion (standard h h') t Ω = Ω from unitary_vacuum h h' t]
  obtain ⟨hi,he⟩ := entropy_of_deriv (S.space T.regular) hd (d := (⟪Ω, V 0 Ω⟫_ℂ).re) (by
    rw [S.put_inner, ite_eq_left ⟨rfl,rfl⟩, inner_smul_right, T.expect_real Ω]
    rfl)
  exact ⟨(S.integrable_swap T.regular hΩ).mpr hi,by rw [S.relative_swap T.regular hΩ, he]⟩

end Perturb.Twist
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
