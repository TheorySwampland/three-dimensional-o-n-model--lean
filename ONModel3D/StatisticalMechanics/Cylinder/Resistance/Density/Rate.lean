module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route.Result
import Mathlib.Tactic

/-! Choose a block of side d*s. Its diagonal anchor has exponential
cost at least 64*Z*s. First fix the shrinkage denominator J, then
increase Z to pay for the short paths and their radius moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Density

structure Rate (β c C W : ℝ) where
  Z : ℝ
  d : ℕ
  J : ℕ
  τ : ℝ
  positive : 1 ≤ Z
  length : 2 ≤ d
  denominator : 0 < J
  truncate : 0 < τ
  large : Z ≤ d
  decay : 64 * Z ≤ c * d
  cost : 1536*C ≤ Z
  change : 7 * Sign.toll β (Route.budget β) J + ((W+2*τ)*d)/J + 2*τ*d ≤ Z/4

variable {β c C W : ℝ}

theorem choose_rate (hβ : 0 < β) (hc : 0 < c) (hW : 0 < W) (C : ℝ) :
    Nonempty (Rate β c C W) := by
  obtain ⟨b,hb⟩ := exists_nat_gt (max 2 (64/c))
  obtain ⟨h₂,hb'⟩ := max_lt_iff.mp hb
  have hb₀ : 0 < (b:ℝ) := zero_lt_two.trans h₂
  have hb₁ : 2 ≤ b := by exact_mod_cast h₂.le
  let τ : ℝ := 1/(32*b)
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨j,hj⟩ := exists_nat_gt (16 * (W+2*τ) * b)
  have hj₀ : 0 < (j:ℝ) := lt_trans (by positivity) hj
  let g := Sign.toll β (Route.budget β) j
  have hg : 0 < g := Sign.toll_pos hβ (Route.budget_pos hβ) (Nat.cast_pos.mp hj₀)
  obtain ⟨z,hz⟩ := exists_nat_gt (max (1536*C) (112*g))
  obtain ⟨hC,hz'⟩ := max_lt_iff.mp hz
  have hz₀ : 0 < (z:ℝ) := lt_trans (by positivity) hz'
  have hz₁ : 1 ≤ z := Nat.cast_pos.mp hz₀
  refine ⟨⟨z,b*z,j,τ,by exact_mod_cast hz₁,hb₁.trans (Nat.le_mul_of_pos_right b hz₁),
    Nat.cast_pos.mp hj₀,hτ,?_,?_,hC.le,?_⟩⟩
  · exact_mod_cast Nat.le_mul_of_pos_left z (by omega : 0 < b)
  · rw [Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hc).mp hb'.le) hz₀.le
  have h₁ : ((W+2*τ)*(b*z))/j ≤ (z:ℝ)/16 := by
    rw [div_le_iff₀ hj₀]
    linarith only [mul_le_mul_of_nonneg_right hj.le hz₀.le]
  have h₃ : 2*τ*(b*z) = (z:ℝ)/16 := by
    unfold τ
    field_simp
    ring
  rw [Nat.cast_mul]
  change 7*g + _ + _ ≤ _
  linarith only [h₁,h₃,hz',hz₀]

namespace Rate

variable (R : Rate β c C W) {s : ℕ}

theorem size (hs : 0 < s) : 0 < R.d*s := Nat.mul_pos (by have := R.length; omega) hs

theorem change_le (hβ : 0 < β) (hs : 0 < s) :
    Sign.toll β (Route.budget β) R.J * (3*((2*s:ℕ):ℝ)+1) +
      (W * (↑(R.d*s) : ℝ) + 2*(R.τ * (↑(R.d*s):ℝ))) / R.J + 2*(R.τ * (↑(R.d*s):ℝ)) ≤
      R.Z*s/4 := by
  have ht := Sign.toll_pos hβ (Route.budget_pos hβ) R.denominator
  have hp : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have he := mul_le_mul_of_nonneg_right R.change (Nat.cast_nonneg s : (0:ℝ) ≤ s)
  push_cast
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_left hp ht.le]

def loss (a : ℝ) (k : ℕ) := a/8 * R.τ / (k*(R.d:ℝ)^3)

theorem loss_pos {a : ℝ} {k : ℕ} (ha : 0 < a) (hk : 0 < k) : 0 < R.loss a k := by
  have hd := lt_of_lt_of_le (by decide : 0 < 2) R.length
  have ht := R.truncate
  unfold loss
  positivity

theorem loss_le (a : ℝ) {k : ℕ} (hk : 0 < k) (s : ℕ) :
    (k:ℝ) * (R.loss a k * (↑(R.d*s) : ℝ)^7) ≤
      (s:ℝ)^3 * ((a/8) * (R.τ*(↑(R.d*s):ℝ)) * (↑(R.d*s):ℝ)^3) := by
  have hd := lt_of_lt_of_le (by decide : 0 < 2) R.length
  unfold loss
  rw [Nat.cast_mul]
  apply le_of_eq
  field_simp

end Rate
end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Density
end
