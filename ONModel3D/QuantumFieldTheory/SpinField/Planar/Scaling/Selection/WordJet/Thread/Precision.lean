module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Accurate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From local record estimates at a single common depth to an arbitrary
precision for the whole path. The required local moment and power are
fixed before one chooses m. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Path

open Finset PowerSeries Real
open Meet.Sparse
open scoped Classical

variable {H : History} {z : Path H} {k m J R : ℕ} {a τ μ E : ℝ}

/-- The two separation errors and two local moment bounds are tested
on the respective laws. Variation involves the local records only. -/
structure Estimates (z : Path H) (k m J : ℕ) (a : ℝ) : Prop where
  left : ∀ x ∈ H.law.atoms, (z.source x).Normalized H.length
  right : ∀ x ∈ H.law.atoms, (z.target x).Normalized H.length
  firstMoment : (∑ x ∈ H.law.atoms, H.law.q x *
    (z.source x).spread (testNorm k a) H.length m a⁻¹ ^ (4*(J+1))) * a ≤ 1
  secondMoment : (∑ x ∈ H.law.atoms, H.law.p x *
    (z.target x).spread realNorm H.length k 1 ^ (4*(J+1))) * a ≤ 1
  firstLoss : ∑ x ∈ H.law.atoms, H.law.q x *
    (z.source x).loss (radius (testNorm k a) m (√a)⁻¹) H.length ≤ a^J
  secondLoss : ∑ x ∈ H.law.atoms, H.law.p x *
    (z.target x).loss (testNorm k a) H.length ≤ a^J
  localBound : z.variation k m a ≤ a^J

theorem Estimates.cost (h : Estimates z k m J a) (ha : 0 < a) (hu : a ≤ 1/256) :
    (∑ x ∈ H.law.atoms, z.control k m (4*(J+1)) a (√a)⁻¹ x) + 3*z.variation k m a ≤
      7 * a^J := by
  have hs := sqrt_pos.mpr ha
  have h₁ : (√a)⁻¹ ≤ √a * a⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ ha, inv_mul_le_iff₀ hs, Real.mul_self_sqrt ha.le]
  have h₂ : a ≤ √a * 1 := by
    rw [mul_one]
    exact le_sqrt_of_sq_le (by
      rw [sq]
      exact mul_le_of_le_one_right ha.le (hu.trans (by norm_num)))
  have hq := Chain.cost ha hu (inv_nonneg.mpr hs.le) (inv_nonneg.mpr ha.le)
    h₁ (by norm_num : (0:ℝ) ≤ 4) le_rfl H.law.right h.left h.firstMoment h.firstLoss
  have hp := Chain.cost ha hu ha.le zero_le_one h₂ (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num) H.law.left h.right h.secondMoment h.secondLoss
  unfold control
  rw [sum_add_distrib]
  linarith only [hp, hq, h.localBound]

theorem Relative.mono {μ' E' : ℝ} (h : z.Relative k m a τ μ E)
    (hμ : μ ≤ μ') (he : E ≤ E') : z.Relative k m a τ μ' E' := by
  obtain ⟨g, hg, hm, hb⟩ := h
  exact ⟨g, hg, hm.trans hμ, fun x hx => ⟨(hb x hx).1, (hb x hx).2.1, (hb x hx).2.2.trans he⟩⟩

/-- A terminal relative error and a discarded probability both bounded
by a prescribed power. The step count may grow up to a⁻¹ here. -/
theorem precision (h : Estimates z k m (2*(R+1)+1) a)
    (h₀ : H.Accurate τ (a^(R+1)) (a^(R+1)) (√a))
    (ha : 0 < a) (hu : a ≤ 1/256) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1/4)
    (hn : H.length * (2*τ) ≤ 1/4) (hl : H.length * a ≤ 1)
    (hm : 2*(R+2) ≤ m+1) : z.Relative k m a τ (a^R) (a^R) := by
  have h₁ : a ≤ 1 := hu.trans (by norm_num)
  have hs := sqrt_pos.mpr ha
  have hs' := sqrt_le_iff.mpr (show 0 ≤ (1/2:ℝ) ∧ a ≤ (1/2)^2 from
    ⟨by norm_num, hu.trans (by norm_num)⟩)
  have h₂ := hs'.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have h₃ := pow_le_of_le_one ha.le h₁ (Nat.succ_ne_zero R)
  have hc := h.cost ha hu
  have hcost : 7 * a^(2*(R+1)+1) ≤ a^(R+1) * a^(R+1) := by
    rw [← pow_add, ← two_mul, pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by linarith only [hu])
  refine (accurate h₀ hτ hτ' hn (h₃.trans h₁) hs'
    (by omega : 0 < 4*(2*(R+1)+1+1)) ((one_le_inv₀ hs).mpr h₂)
    (pow_pos ha (R+1)) (h₃.trans (hu.trans (by norm_num))) (hc.trans hcost)).mono ?_ ?_
  · rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left hu (pow_nonneg ha.le R), pow_nonneg ha.le R]
  · have ht := pow_le_pow_of_le_one hs.le h₂ hm
    rw [pow_mul, sq_sqrt ha.le] at ht
    have ht' : H.length * (√a)^(m+1) ≤ a^(R+1) := by
      refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans ?_
      rw [pow_succ _ (R+1), mul_left_comm]
      exact mul_le_of_le_one_right (by positivity) hl
    rw [inv_inv]
    rw [pow_succ a R] at ht' ⊢
    linarith only [ht', mul_le_mul_of_nonneg_left hu (pow_nonneg ha.le R), pow_nonneg ha.le R]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Path
