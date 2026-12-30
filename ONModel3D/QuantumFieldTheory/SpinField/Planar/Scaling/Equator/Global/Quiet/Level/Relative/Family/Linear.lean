module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Family.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Gain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Value
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Balance
import UniqueCFT.Analysis.Modular.Logarithm.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The relative entropies of one state with respect to two reference
vectors differ by a linear functional of the state. It is the derivative
of the cocycle of the two references, which belongs to the algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Relative.Family

open Complex Filter MeasureTheory Set
open UniqueCFT.Modular
open UniqueCFT.Modular.Logarithm (hasDerivAt_motion)
open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a b ψ : H}

private theorem small_deriv {r : ℝ → ℂ} {m : ℝ → ℝ} (hm : HasDerivAt m 0 0) (hm₀ : m 0 = 0)
    (hb : ∀ t, ‖r t‖ ≤ m t) : HasDerivAt r 0 0 := by
  have hr₀ : r 0 = 0 := norm_le_zero_iff.mp ((hb 0).trans_eq hm₀)
  rw [hasDerivAt_iff_isLittleO] at hm ⊢
  simp only [hr₀, hm₀, smul_zero, sub_zero] at hm ⊢
  exact (Asymptotics.IsBigO.of_bound 1 (.of_forall fun t => by
    rw [one_mul]
    exact (hb t).trans (le_abs_self _))).trans_isLittleO hm

private theorem re_deriv {f : ℝ → ℂ} {d : ℝ} (hf : HasDerivAt f (I * d) 0) :
    HasDerivAt (fun t => 1 - (f t).re) 0 0 := by
  have h := (reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hf).const_sub 1
  rw [reCLM_apply, I_mul_re, ofReal_im, neg_zero, neg_zero] at h
  exact h

/-- The matrix element of the relative modular group with respect to a. -/
private theorem reading_deriv (r : Regular M a ψ) (hψ : ‖ψ‖ = 1)
    (hi : IntegrableOn (integrand (score M (expect ψ) (expect a))) (Ioi 0)) :
    HasDerivAt (fun t : ℝ => ⟪ψ, (slot H).part r 0 1 t ψ⟫_ℂ)
      (I * ((relative M (expect ψ) (expect a) / (2 * Real.pi) : ℝ) : ℂ)) 0 ∧
      ⟪ψ, (slot H).part r 0 1 0 ψ⟫_ℂ = 1 := by
  let S := slot H
  have h₁ := hasDerivAt_motion (S.space r) (S.put 0 1 ψ) ((S.integrable_swap r hψ).mp hi)
  rw [← S.relative_swap r hψ] at h₁
  have e₁ : (fun t : ℝ => ⟪S.put 0 1 ψ, motion (S.space r) t (S.put 0 1 ψ)⟫_ℂ) =
      fun t => ⟪ψ, S.part r 0 1 t ψ⟫_ℂ := funext fun t => by
    change ⟪S.put 0 1 ψ, S.flow r t (S.put 0 1 ψ)⟫_ℂ = _
    rw [S.flow_put, S.put_inner, ite_eq_left ⟨rfl,rfl⟩]
  rw [e₁] at h₁
  refine ⟨h₁,?_⟩
  have h₂ := congrFun e₁ 0
  rw [motion_zero, inner_self_eq_norm_sq_to_K, S.put_norm, hψ] at h₂
  rw [← h₂]
  simp

/-- The cocycle of two reference vectors. -/
def cocycle (r : Regular M a b) (t : ℝ) : H →L[ℂ] H := (Grid.chain (slot H) r t).choose

theorem cocycle_mem (r : Regular M a b) (t : ℝ) : cocycle r t ∈ M :=
  (Grid.chain (slot H) r t).choose_spec.1

private theorem cocycle_norm (r : Regular M a b) (t : ℝ) (x : H) : ‖cocycle r t x‖ = ‖x‖ := by
  let S := slot H
  have h₁ := (Grid.chain S r t).choose_spec.2.1 (motion (standard r.last r.last') (-t) x)
  rw [← motion_add, add_neg_cancel, motion_zero] at h₁
  change _ = cocycle r t x at h₁
  rw [← h₁, S.part_norm r]
  exact (motion (standard r.last r.last') (-t)).norm_map x

/-- The difference of two relative entropies is linear in the state. -/
theorem hasDerivAt_cocycle (r : Regular M a b) (ra : Regular M a ψ) (rb : Regular M b ψ)
    (hψ : ‖ψ‖ = 1)
    (ha : IntegrableOn (integrand (score M (expect ψ) (expect a))) (Ioi 0))
    (hb : IntegrableOn (integrand (score M (expect ψ) (expect b))) (Ioi 0)) :
    HasDerivAt (fun t : ℝ => ⟪ψ, cocycle r t ψ⟫_ℂ)
      (I * (((relative M (expect ψ) (expect a) - relative M (expect ψ) (expect b)) /
        (2 * Real.pi) : ℝ) : ℂ)) 0 := by
  let S := slot H
  obtain ⟨h₃,h₃₀⟩ := reading_deriv ra hψ ha
  obtain ⟨h₂,h₂₀⟩ := reading_deriv rb hψ hb
  let p (t : ℝ) := S.part rb 0 1 t ψ
  let q (t : ℝ) := S.part ra 0 1 t ψ
  let w (t : ℝ) := cocycle r t
  have hw (t : ℝ) : q t = w t (p t) := (Grid.chain S r t).choose_spec.2.2 ψ ra rb ψ
  have hz : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]
    simp
  let X (t : ℝ) : ℂ := ⟪ψ, cocycle r t ψ⟫_ℂ - (⟪ψ, q t⟫_ℂ - ⟪ψ, p t⟫_ℂ + 1)
  have hm := ((re_deriv h₂).const_mul 3).add (re_deriv h₃)
  rw [mul_zero, add_zero] at hm
  have hX : HasDerivAt X 0 0 := by
    refine small_deriv hm ?_ fun t => ?_
    · change 3 * (1 - (⟪ψ, S.part rb 0 1 0 ψ⟫_ℂ).re) + (1 - (⟪ψ, S.part ra 0 1 0 ψ⟫_ℂ).re) = 0
      rw [h₂₀, h₃₀, one_re]
      norm_num
    · have hp := Slot.defect hψ (v := p t) (by rw [S.part_norm rb, hψ])
      have hq := Slot.defect hψ (v := q t) (by rw [S.part_norm ra, hψ])
      rw [← inner_conj_symm, conj_re] at hp hq
      let y := star (w t) ψ - ψ
      have hy : ‖y‖ ≤ ‖p t - ψ‖ + ‖q t - ψ‖ := by
        have h₁ : ‖star (w t) ψ‖ ≤ 1 := by
          have ho : ‖star (w t)‖ ≤ 1 := by
            rw [norm_star]
            exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
              rw [one_mul]
              exact (cocycle_norm r t x).le
          exact ((star (w t)).le_of_opNorm_le ho ψ).trans_eq (by rw [hψ, mul_one])
        have h₂ : ‖y‖ ^ 2 ≤ ‖w t ψ - ψ‖ ^ 2 := by
          have hc : (⟪star (w t) ψ, ψ⟫_ℂ).re = (⟪w t ψ, ψ⟫_ℂ).re := by
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
              ← inner_conj_symm, conj_re]
          rw [@norm_sub_sq ℂ, @norm_sub_sq ℂ]
          change ‖star (w t) ψ‖ ^ 2 - 2 * (⟪star (w t) ψ, ψ⟫_ℂ).re + ‖ψ‖ ^ 2 ≤
            ‖w t ψ‖ ^ 2 - 2 * (⟪w t ψ, ψ⟫_ℂ).re + ‖ψ‖ ^ 2
          rw [hc, cocycle_norm r t ψ, hψ]
          have := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
          linarith only [this]
        have h₃ : ‖w t ψ - ψ‖ ≤ ‖p t - ψ‖ + ‖q t - ψ‖ := by
          have he : w t ψ - ψ = w t (ψ - p t) + (q t - ψ) := by
            rw [map_sub, hw]
            abel
          rw [he]
          refine (norm_add_le _ _).trans ?_
          rw [cocycle_norm r t, norm_sub_rev]
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h₂ |>.trans h₃
      have he : X t = -⟪y, p t - ψ⟫_ℂ := by
        have hs (x : H) : ⟪star (w t) ψ, x⟫_ℂ = ⟪ψ, w t x⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
        dsimp only [X, y]
        rw [inner_sub_left, inner_sub_right, inner_sub_right, hs, hs, ← hw, hz]
        change ⟪ψ, w t ψ⟫_ℂ - _ = _
        ring
      rw [he, norm_neg]
      refine (norm_inner_le_norm _ _).trans ?_
      have hl := mul_le_mul_of_nonneg_right hy (norm_nonneg (p t - ψ))
      change ‖y‖ * ‖p t - ψ‖ ≤ 3 * (1 - (⟪ψ, p t⟫_ℂ).re) + (1 - (⟪ψ, q t⟫_ℂ).re)
      linarith only [hl,hp,hq,sq_nonneg (‖p t - ψ‖ - ‖q t - ψ‖)]
  have hd := hX.add ((h₃.sub h₂).add_const 1)
  have hf : (fun t : ℝ => ⟪ψ, cocycle r t ψ⟫_ℂ) =
      fun t => X t + (⟪ψ, q t⟫_ℂ - ⟪ψ, p t⟫_ℂ + 1) := funext fun t => by
    dsimp only [X]
    ring
  rw [hf]
  refine hd.congr_deriv ?_
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Relative.Family
