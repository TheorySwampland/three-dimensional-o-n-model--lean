module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Distribute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Summation over the observation time cancels the averaging length.
Only the factor multiplying the boundary and smoothing errors depends
on the rate of the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak

open Selection.Speed Finset

def coefficient : ℝ := 4 * factor

def loss (ν : ℝ) : ℝ := 9 + factor * mass ν

theorem coefficient_pos : 0 < coefficient := mul_pos (by norm_num) factor_pos

theorem loss_pos {ν : ℝ} (hν : 0 < ν) : 0 < loss ν :=
  add_pos (by norm_num) (mul_pos factor_pos (mass_pos hν))

variable {b : ℝ → ℝ} {t₀ β ν L R κ B : ℝ} {p r : ℕ}

private theorem averaged_le (hν : 0 < ν) (hν' : ν ≤ 1) (J : Finset ℕ)
    (g : ℕ → ℝ) (hg : ∀ l, 0 ≤ g l) :
    factor / width ν * (∑ j ∈ J, ∑ l ∈ J, weight ν j l * g l) ≤
      coefficient * ∑ l ∈ J, g l := by
  have hn : 1 ≤ (width ν : ℝ) := by exact_mod_cast
    (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.cast_pos.mp (width_pos hν))))
  have hm := mass_le hν hn (width_bounds hν hν').1
  have hh : factor / width ν * mass ν ≤ coefficient := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (width_pos hν), coefficient]
    exact (mul_le_mul_of_nonneg_left hm factor_pos.le).trans_eq (by ring)
  rw [sum_comm, mul_sum, mul_sum]
  apply sum_le_sum
  intro l _
  rw [← sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (sum_weight hν J l)
    (div_nonneg factor_pos.le (width_pos hν).le)).trans hh) (hg l)

private theorem combine {x y z a d : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ha : 0 ≤ a)
    (hd : d ≤ x ∨ d ≤ y ∨ d ≤ z ∨ d ≤ a) : d ≤ x + y + z + a := by
  rcases hd with h | h | h | h <;> linarith only [hx, hy, hz, ha, h]

/-- Recovery of the complete squared amplitude from the active sites,
with the same coefficient for every positive rate at most one. -/
theorem Width.recovery (hw : Width b t₀ β ν L R κ) (hκ : 0 < κ)
    (hν : 0 < ν) (hν' : ν ≤ 1) (hb : ∀ s ≥ t₀, 0 ≤ b s) (hB : ∀ s ≥ t₀, b s ≤ B)
    (he : Slow β ν L) (hL : L ≤ p) (hR : (r : ℝ) ≤ R) :
    let a := amplitude b t₀ β ν L R
    squares a p r ≤ coefficient * (∑ l ∈ Ico p r, activeCost b a κ l) +
      loss ν * (squares (sigma β ν L R) p r +
        exponential b t₀ ν p ^ 2 + exponential b t₀ ν r ^ 2) := by
  let a := amplitude b t₀ β ν L R
  let H := exponential b t₀ ν
  let J := Ico p r
  let g (l : ℕ) := activeCost b a κ l
  have hg (l : ℕ) : 0 ≤ g l := active_nonneg _ _ _ _
  have h₁ : squares a p r ≤ ∑ j ∈ J,
      (9 * sigma β ν L R j ^ 2 + factor * (weight ν j p * H p ^ 2) +
      factor * (weight ν j r * H r ^ 2) +
      factor / width ν * ∑ l ∈ J, weight ν j l * g l) := by
    apply sum_le_sum
    intro j hj
    refine combine (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg factor_pos.le (mul_nonneg (weight_pos _ _ _).le (sq_nonneg _)))
      (mul_nonneg factor_pos.le (mul_nonneg (weight_pos _ _ _).le (sq_nonneg _)))
      (mul_nonneg (div_nonneg factor_pos.le (width_pos hν).le)
        (sum_nonneg fun _ _ => mul_nonneg (weight_pos _ _ _).le (hg _))) ?_
    rcases le_or_gt (H j) (2 * sigma β ν L R j) with h | h
    · left
      have hle : a j ≤ 3 * sigma β ν L R j := by
        unfold a amplitude
        unfold H at h
        linarith only [h]
      exact (pow_le_pow_left₀ (amplitude_nonneg hν.le hb hB _ _ _ _) hle 2).trans_eq (by ring)
    right
    rcases hw.distribute hκ hν hν' hb hB he hL hR hj h with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · right
      right
      rw [div_mul_eq_mul_div, le_div_iff₀' (width_pos hν)]
      exact h'
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← mul_sum, ← sum_mul, ← sum_mul] at h₁
  have h₂ := averaged_le hν hν' J g hg
  have hs (n : ℕ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (sum_weight hν J n) (sq_nonneg (H n))) factor_pos.le
  change squares a p r ≤ coefficient * (∑ l ∈ J, g l) +
    loss ν * (squares (sigma β ν L R) p r + H p ^ 2 + H r ^ 2)
  have hpos := mul_nonneg (mul_pos factor_pos (mass_pos hν)).le
    (squares_nonneg (sigma β ν L R) p r)
  unfold loss
  change 9 * squares (sigma β ν L R) p r + _ + _ + _ ≥ squares a p r at h₁
  linarith only [h₁, h₂, hs p, hs r, hpos, sq_nonneg (H p), sq_nonneg (H r)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak
