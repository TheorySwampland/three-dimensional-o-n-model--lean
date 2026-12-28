module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover all prescribed positive orders in total variation. The
two discarded integrals are controlled separately in the original
laws. Smaller terminal records may be obtained afterwards. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread

open Filter Finset PowerSeries Real
open Meet.Sparse
open scoped Classical

variable {H : History} {z : Path H} {k m j A : ℕ} {a τ δ ε W : ℝ}

namespace Path

/-- A weighted sum of the absolute coefficient errors over the true
terminal record. The weighting parameter a is the displacement scale. -/
def terminal (z : Path H) (k m : ℕ) (a : ℝ) : ℝ :=
  ∑ x ∈ H.law.atoms, testNorm k a (C (H.law.p x) * z.second x H.length -
    C (H.law.q x) * read m (z.first x H.length))

theorem terminal_bound (h : z.Relative k m a τ (ε^2) δ)
    (hd : 0 ≤ δ) (he : 0 ≤ ε) (hw : 0 ≤ W) (hm : ∑ x ∈ H.law.atoms, H.law.q x ≤ 1)
    (hs : ∑ x ∈ H.law.atoms, H.law.q x *
      testNorm k a (read m (z.first x H.length)) ^ 2 ≤ W^2)
    (ht : ∑ x ∈ H.law.atoms, H.law.p x *
      testNorm k a (z.second x H.length) ^ 2 ≤ W^2) :
    z.terminal k m a ≤ δ + 2 * ε * W := by
  obtain ⟨g, hg, hb, hu⟩ := h
  have hsub := hg.trans (H.subset _)
  have hp x (hx : x ∈ H.law.atoms \ g) := H.law.left x (mem_sdiff.mp hx).1
  have hq x (hx : x ∈ H.law.atoms \ g) := H.law.right x (mem_sdiff.mp hx).1
  rw [sum_add_distrib] at hb
  have hp' := (le_add_of_nonneg_right (sum_nonneg hq)).trans hb
  have hq' := (le_add_of_nonneg_left (sum_nonneg hp)).trans hb
  have hp₀ := first_moment hw he hp hp' (restrict_square sdiff_subset H.law.left ht)
  have hq₀ := first_moment hw he hq hq' (restrict_square sdiff_subset H.law.right hs)
  rw [terminal, ← sum_sdiff hsub, add_comm δ]
  refine add_le_add ?_ ?_
  · have h₂ := add_le_add hp₀ hq₀
    rw [← sum_add_distrib, ← add_mul, ← two_mul] at h₂
    refine le_trans (sum_le_sum fun x hx => ?_) h₂
    refine (map_sub_le_add _ _ _).trans_eq ?_
    rw [test_scale, test_scale, abs_of_nonneg (hp x hx), abs_of_nonneg (hq x hx)]
  · refine le_trans (b := ∑ x ∈ g, H.law.q x * δ) (sum_le_sum fun x hx => ?_) ?_
    · obtain ⟨_, hqx, hx'⟩ := hu x hx
      rw [← relative_norm hqx]
      exact mul_le_mul_of_nonneg_left hx' hqx.le
    · rw [← sum_mul]
      exact mul_le_of_le_one_left hd
        ((sum_le_sum_of_subset_of_nonneg hsub fun x hx _ => H.law.right x hx).trans hm)

theorem terminal_power (ha : 0 < a) (hu : a ≤ 1/4)
    (h : z.Relative k m a τ (a^(2*(A+2))) (a^(2*(A+2))))
    (hm : ∑ x ∈ H.law.atoms, H.law.q x ≤ 1)
    (hs : ∑ x ∈ H.law.atoms, H.law.q x *
      testNorm k a (read m (z.first x H.length)) ^ 2 ≤ (a⁻¹)^2)
    (ht : ∑ x ∈ H.law.atoms, H.law.p x *
      testNorm k a (z.second x H.length) ^ 2 ≤ (a⁻¹)^2) :
    z.terminal k m a ≤ a^A := by
  have hu' : a ≤ 1 := hu.trans (by norm_num)
  rw [mul_comm 2, pow_mul] at h
  refine (terminal_bound h (sq_nonneg _) (by positivity) (by positivity) hm hs ht).trans ?_
  rw [← pow_mul, mul_assoc, pow_succ a (A+1), mul_inv_cancel_right₀ ha.ne']
  have hv := pow_le_pow_of_le_one ha.le hu' (show A+1 ≤ (A+2)*2 by omega)
  rw [pow_succ a A] at hv ⊢
  linarith only [hv, mul_le_mul_of_nonneg_left hu (pow_nonneg ha.le A), pow_nonneg ha.le A]

def targetRow (z : Path H) (j : ℕ) (x : H.law.Ω) : ℝ :=
  H.law.p x * coeff j (z.second x H.length)

def sourceRow (z : Path H) (m j : ℕ) (x : H.law.Ω) : ℝ :=
  H.law.q x * coeff j (read m (z.first x H.length))

theorem recover (ha : 0 < a) (hu : a ≤ 1) (h : z.terminal k m a ≤ a^(A+k)) (hj : j ≤ k) :
    Meet.Sparse.variation H.law.atoms (z.targetRow j) (z.sourceRow m j) ≤ a^A := by
  apply le_of_mul_le_mul_right _ (pow_pos ha j)
  rw [Meet.Sparse.variation, sum_mul, ← pow_add]
  refine le_trans ?_ (h.trans (pow_le_pow_of_le_one ha.le hu (Nat.add_le_add_left hj A)))
  refine sum_le_sum fun x _ => ?_
  have hb := coeff_le_radius realNorm k a hj (C (H.law.p x) * z.second x H.length -
    C (H.law.q x) * read m (z.first x H.length))
  rw [map_sub, coeff_C_mul, coeff_C_mul, realNorm_eq, abs_of_pos ha] at hb
  exact hb

end Path

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread
