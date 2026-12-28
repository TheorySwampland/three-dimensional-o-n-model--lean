module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Thread
import Mathlib.Tactic.Positivity

/-! The scaled positive-degree moments are taken in the original law,
before forgetting paths. Each order is fixed independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse

open Real Filter Finset

open WordJet WordJet.Thread PowerSeries

variable {H : History} {z : Thread.Path H} {m d : ℕ} {a K : ℝ}

/-- The zeroth coefficient in the stationary variable, at one fixed
homogeneous degree in the actual expansion. -/
def coefficient (z : Thread.Path H) (j : ℕ) (x : H.law.Ω) :=
  coeff 0 (coeff j (z.first x H.length))

theorem centered_evaluation (z : Thread.Path H) (x : H.law.Ω)
    (hx : coefficient z 0 x = 1) (m : ℕ) (a : ℝ) :
    (evaluation z m x - 1) / a =
      ∑ i ∈ range m, coefficient z (i+1) x / a := by
  rw [evaluation, WordJet.read, map_sum, sum_range_succ']
  change ((∑ i ∈ range m, coefficient z (i+1) x) + coefficient z 0 x - 1) / a = _
  rw [hx, add_sub_cancel_right]
  simp only [div_eq_mul_inv, sum_mul]

theorem centered_moment (hd : 0 < d) (hK : 0 ≤ K)
    (hc : ∀ x ∈ H.law.atoms, coefficient z 0 x = 1)
    (hm : ∀ i ∈ range m, ∑ x ∈ H.law.atoms, H.law.q x *
      |coefficient z (i+1) x / a| ^ d ≤ K) :
    ∑ x ∈ H.law.atoms, H.law.q x * |(evaluation z m x - 1) / a| ^ d ≤
      (m:ℝ)^(d+1) * K := by
  by_cases h : m = 0
  · subst m
    have hzero (x) (hx : x ∈ H.law.atoms) :
        H.law.q x * |(evaluation z 0 x - 1) / a| ^ d = 0 := by
      rw [centered_evaluation _ _ (hc x hx), range_zero, sum_empty, abs_zero,
        zero_pow hd.ne', mul_zero]
    rw [sum_eq_zero hzero]
    exact mul_nonneg (by positivity) hK

  have hs := sum_moment H.law.right (show (range m).Nonempty from
    ⟨0, mem_range.mpr (Nat.pos_of_ne_zero h)⟩)
    (fun x i => |coefficient z (i+1) x / a|) (fun _ _ _ _ => abs_nonneg _) hm
  rw [card_range] at hs
  refine le_trans (sum_le_sum fun x hx => ?_) hs
  rw [centered_evaluation _ _ (hc x hx)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
    (abs_sum_le_sum_abs _ _) d) (H.law.right x hx)

variable {ι : Type*} {l : Filter ι} {u : ι → ℝ} {F : ι → History}
    {v : ∀ s, Thread.Path (F s)}

/-- One high moment per positive degree in the actual law. Its finite
sum controls the corresponding moment of the whole evaluated remainder. -/
theorem positive_moment (ha : PositiveScale l u)
    (hc : ∀ᶠ s in l, ∀ x ∈ (F s).law.atoms, coefficient (v s) 0 x = 1)
    (hm : ∀ i : ℕ, ∀ᶠ s in l, ∑ x ∈ (F s).law.atoms, (F s).law.q x *
      |coefficient (v s) (i+1) x / u s| ^ d ≤ (√(u s))⁻¹)
    (hd : 0 < d) (m : ℕ) :
    ∀ᶠ s in l, ∑ x ∈ (F s).law.atoms, (F s).law.q x *
      |(evaluation (v s) m x - 1)/u s| ^ d ≤ (u s)⁻¹ := by
  have he := (eventually_all_finset (range m)).mpr (fun i _ => hm i)
  have hb := ha.zero.sqrt
  rw [Real.sqrt_zero] at hb
  have ht := hb.const_mul ((m:ℝ)^(d+1))
  rw [mul_zero] at ht
  filter_upwards [hc, he, ha.pos, ht.eventually_le_const zero_lt_one] with s hs hh hp hu
  have hpos := Real.sqrt_pos.mpr hp
  refine (centered_moment hd (inv_nonneg.mpr hpos.le) hs hh).trans ?_
  rw [← Real.sq_sqrt hp.le, Real.sqrt_sq hpos.le, ← inv_pow, sq]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hpos.le)
  rw [← one_div, le_div_iff₀ hpos]
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse
