module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Family
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Estimate
import Mathlib.Tactic.Linarith

/-! The square sums of the steps of the second and third cumulants are bounded in terms of
the square sum of the signals, so that the changes inside the phases vanish for many reports. See
slow/triangle.md, the frozen tables, and positive/change.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open MeasureTheory Finset Table.Partition Table.Partition.Series
open Report (Record Known Same sign)

section Steps

variable {V : Type} [Fintype V] {K : ℕ}

/-- The square sums of the replies. -/
def sizeOne (F : Flow V K) : ℝ := ∑ k, ∑ x, F.first k x ^ 2

def sizeTwo (F : Flow V K) : ℝ := ∑ k, ∑ x, ∑ y, F.second k x y ^ 2

def sizeThree (F : Flow V K) : ℝ := ∑ k, ∑ x, ∑ y, ∑ z, F.third k x y z ^ 2

theorem sum_mul_le_mul {a b : Fin K → ℝ} (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) :
    ∑ k, a k * b k ≤ (∑ k, a k) * ∑ k, b k := by
  rw [sum_mul]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (single_le_sum (fun k _ => hb k)
    (mem_univ k)) (ha k)

omit [Fintype V] in
theorem sum_steps_le (F : Flow V K) {g : ℕ → ℝ} {h : Fin K → ℝ} (hh : ∀ k, 0 ≤ h k)
    (H : ∀ k : Fin K, k.val < F.τ → g k.val ≤ h k) : ∑ j ∈ range F.τ, g j ≤ ∑ k, h k := by
  classical
  have h1 : ∑ j ∈ range F.τ, g j ≤ ∑ j ∈ range F.τ, if hj : j < K then h ⟨j,hj⟩ else 0 :=
    sum_le_sum fun j hj => by
      have h2 := mem_range.mp hj
      rw [dite_eq_left (h2.trans_le F.τ_le)]
      exact H ⟨j,h2.trans_le F.τ_le⟩ h2
  refine h1.trans ((sum_le_sum_of_subset_of_nonneg (range_mono F.τ_le) fun j _ _ => ?_).trans ?_)
  · split_ifs
    · exact hh _
    · exact le_rfl
  · rw [sum_range]
    exact le_of_eq (sum_congr rfl fun k _ => dite_eq_left k.isLt)

theorem moveTwo_le (F : Flow V K) (hθ : ∀ k, |F.θ k| ≤ 2) :
    moveTwo F ≤ 8 * sizeTwo F + 32 * sizeOne F ^ 2 := by
  have h1 : moveTwo F ≤ ∑ k, (8 * ∑ x, ∑ y, F.second k x y ^ 2 +
      32 * ((∑ x, F.first k x ^ 2) * ∑ y, F.first k y ^ 2)) := by
    refine sum_steps_le F (fun k => by positivity) fun k hk => ?_
    rw [sum_mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [F.two_succ k hk, add_sub_cancel_left]
    have h2 : F.θ k ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hθ k) 2
      rw [sq_abs] at this; linarith
    have h3 : (F.θ k ^ 2)^2 ≤ 16 := by nlinarith [sq_nonneg (F.θ k)]
    have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (F.second k x y))
    have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (F.first k x * F.first k y))
    have h6 := sq_nonneg (F.θ k * F.second k x y + F.θ k ^ 2 * (F.first k x * F.first k y))
    nlinarith
  refine h1.trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sizeTwo, sizeOne, sq]
  have h2 := sum_mul_le_mul (a := fun k => ∑ x, F.first k x ^ 2) (b := fun k => ∑ x, F.first k x ^ 2)
    (fun k => sum_nonneg fun _ _ => sq_nonneg _) fun k => sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem moveThree_le (F : Flow V K) (hθ : ∀ k, |F.θ k| ≤ 2) : moveThree F ≤
    20 * sizeThree F + 240 * (sizeOne F * sizeTwo F) + 1280 * sizeOne F ^ 3 := by
  let a : Fin K → ℝ := fun k => ∑ x, F.first k x ^ 2
  let b : Fin K → ℝ := fun k => ∑ x, ∑ y, F.second k x y ^ 2
  have ha (k : Fin K) : 0 ≤ a k := sum_nonneg fun _ _ => sq_nonneg _
  have hb (k : Fin K) : 0 ≤ b k := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h1 : moveThree F ≤ ∑ k, (20 * ∑ x, ∑ y, ∑ z, F.third k x y z ^ 2 + 240 * (a k * b k) +
      1280 * (a k * (a k * a k))) := by
    refine sum_steps_le F (fun k => by have := ha k; have := hb k; positivity) fun k hk => ?_
    have e₁ : a k * b k = ∑ x, ∑ y, ∑ z, F.first k x ^ 2 * F.second k y z ^ 2 := by
      rw [show a k * b k = ∑ x, F.first k x ^ 2 * b k from sum_mul _ _ _]
      exact sum_congr rfl fun x _ => by simp only [b, mul_sum]
    have e₂ : a k * b k = ∑ x, ∑ y, ∑ z, F.first k y ^ 2 * F.second k x z ^ 2 := by
      rw [e₁, sum_comm]
    have e₃ : a k * b k = ∑ x, ∑ y, ∑ z, F.first k z ^ 2 * F.second k x y ^ 2 := by
      rw [e₂]; exact sum_congr rfl fun x _ => sum_comm
    have e₄ : a k * (a k * a k) =
        ∑ x, ∑ y, ∑ z, F.first k x ^ 2 * (F.first k y ^ 2 * F.first k z ^ 2) := by
      rw [show a k * (a k * a k) = ∑ x, F.first k x ^ 2 * (a k * a k) from sum_mul _ _ _]
      refine sum_congr rfl fun x _ => ?_
      rw [show a k * a k = ∑ y, ∑ z, F.first k y ^ 2 * F.first k z ^ 2 from sum_mul_sum _ _ _ _]
      simp only [mul_sum]
    have e₅ : 240 * (a k * b k) = 80 * (a k * b k) + 80 * (a k * b k) + 80 * (a k * b k) := by ring
    rw [e₅, e₄]
    nth_rewrite 1 [e₁]
    nth_rewrite 1 [e₂]
    rw [e₃]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
    have h2 : F.θ k ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hθ k) 2
      rw [sq_abs] at this; linarith
    have h0 := sq_nonneg (F.θ k)
    have h3 : (F.θ k ^ 2)^2 ≤ 16 := by nlinarith
    have h4 : (F.θ k ^ 2)^3 ≤ 64 := by
      have := pow_le_pow_left₀ h0 h2 3
      linarith
    let t₁ := F.θ k * F.third k x y z
    let t₂ := F.θ k ^ 2 * (F.first k x * F.second k y z)
    let t₃ := F.θ k ^ 2 * (F.first k y * F.second k x z)
    let t₄ := F.θ k ^ 2 * (F.first k z * F.second k x y)
    let t₅ := 2 * F.θ k ^ 3 * (F.first k x * F.first k y * F.first k z)
    have s₀ : (t₁ - (t₂ + t₃ + t₄) + t₅)^2 ≤ 5 * (t₁^2 + t₂^2 + t₃^2 + t₄^2 + t₅^2) := by
      nlinarith [sq_nonneg (t₁+t₂), sq_nonneg (t₁+t₃), sq_nonneg (t₁+t₄), sq_nonneg (t₁-t₅),
        sq_nonneg (t₂-t₃), sq_nonneg (t₂-t₄), sq_nonneg (t₂+t₅), sq_nonneg (t₃-t₄),
        sq_nonneg (t₃+t₅), sq_nonneg (t₄+t₅)]
    have s₁ := mul_le_mul_of_nonneg_right h2 (sq_nonneg (F.third k x y z))
    have s₂ := mul_le_mul_of_nonneg_right h3 (sq_nonneg (F.first k x * F.second k y z))
    have s₃ := mul_le_mul_of_nonneg_right h3 (sq_nonneg (F.first k y * F.second k x z))
    have s₄ := mul_le_mul_of_nonneg_right h3 (sq_nonneg (F.first k z * F.second k x y))
    have s₅ := mul_le_mul_of_nonneg_right h4 (sq_nonneg (F.first k x * F.first k y * F.first k z))
    have q₁ : t₁^2 = F.θ k ^ 2 * F.third k x y z ^ 2 := by simp only [t₁]; ring
    have q₂ : t₂^2 = (F.θ k ^ 2)^2 * (F.first k x * F.second k y z)^2 := by simp only [t₂]; ring
    have q₃ : t₃^2 = (F.θ k ^ 2)^2 * (F.first k y * F.second k x z)^2 := by simp only [t₃]; ring
    have q₄ : t₄^2 = (F.θ k ^ 2)^2 * (F.first k z * F.second k x y)^2 := by simp only [t₄]; ring
    have q₅ : t₅^2 = 4 * ((F.θ k ^ 2)^3 * (F.first k x * F.first k y * F.first k z)^2) := by
      simp only [t₅]; ring
    have q₀ : F.three (k.val+1) x y z - F.three k.val x y z = t₁ - (t₂ + t₃ + t₄) + t₅ := by
      rw [F.three_succ k hk]
      simp only [t₁, t₂, t₃, t₄, t₅]; ring
    rw [q₀]
    refine s₀.trans ?_
    rw [q₁, q₂, q₃, q₄, q₅]
    rw [mul_pow] at s₂ s₃ s₄ s₅ ⊢
    simp only [mul_pow] at s₂ s₃ s₄ s₅ ⊢
    linarith
  refine h1.trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have h2 := sum_mul_le_mul ha hb
  have h3 := (sum_mul_le_mul ha fun k => mul_nonneg (ha k) (ha k)).trans
    (mul_le_mul_of_nonneg_left (sum_mul_le_mul ha ha) (sum_nonneg fun k _ => ha k))
  have h4 : sizeOne F ^ 3 = (∑ k, a k) * ((∑ k, a k) * ∑ k, a k) := by
    simp only [sizeOne, a]; ring
  rw [h4]
  change _ ≤ 20 * sizeThree F + 240 * ((∑ k, a k) * ∑ k, b k) + _
  change 20 * sizeThree F + _ + _ ≤ _
  linarith

end Steps

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
