module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Cutoff
import Mathlib.Tactic

/-! A prediction from an observed set at distance `r` from the reading has second
moment at most `A / r`, if `A` bounds the coupling between any two consecutive
layers, continuity/predict-ward.md, the remark after (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open Function
open scoped InnerProductSpace

variable {V : Type} [Fintype V] {N : ℕ+} {J : V → V → ℝ} {h : V → SpinSpace N}
  {e f : SpinSpace N}

/-- The coupling between the layers `k` and `k + 1`. -/
def layerCoupling (J : V → V → ℝ) (l : V → ℕ) (k : ℕ) : ℝ :=
  ∑ x, ∑ y, if l x = k ∧ l y = k + 1 then J x y else 0

/-- The energy of a linear ramp across `r` layers. -/
theorem energyOfRate_ramp_le (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) {l : V → ℕ}
    (hl : ∀ x y, J x y ≠ 0 → l y ≤ l x + 1) {r : ℕ} (hr : 0 < r) {A : ℝ}
    (hA : ∀ k < r, layerCoupling J l k ≤ A) :
    energyOfRate J (fun x => ((min (l x) r : ℕ) : ℝ) / r) ≤ A / r := by
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  let q (x y : V) : ℝ := ∑ k ∈ Finset.range r, if l x = k ∧ l y = k + 1 then J x y else 0
  have hq0 (x y : V) : 0 ≤ q x y := Finset.sum_nonneg fun k _ => by
    split_ifs
    exacts [hJ0 x y, le_rfl]
  have hq {x y : V} (h1 : l y = l x + 1) (h2 : l x < r) : q x y = J x y := by
    simp only [q]
    rw [Finset.sum_eq_single_of_mem (l x) (Finset.mem_range.mpr h2) fun k _ hk => by
      simp [Ne.symm hk]]
    simp [h1]
  have hp (x y : V) : J x y * (((min (l x) r : ℕ) : ℝ) / r - ((min (l y) r : ℕ) : ℝ) / r) ^ 2 ≤
      (q x y + q y x) / (r:ℝ) ^ 2 := by
    rw [← sub_div, div_pow, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    by_cases hz : J x y = 0
    · rw [hz, zero_mul]
      exact add_nonneg (hq0 x y) (hq0 y x)
    have h1 := hl x y hz
    have h2 := hl y x (by rwa [hJ y x])
    rcases lt_trichotomy (l x) (l y) with h3 | h3 | h3
    · have h4 : l y = l x + 1 := by omega
      by_cases h5 : l x < r
      · have h6 : min (l x) r = l x := min_eq_left h5.le
        have h7 : min (l y) r = l x + 1 := by omega
        rw [h6, h7, hq h4 h5]
        push_cast
        have := hq0 y x
        nlinarith
      · have h6 : min (l x) r = min (l y) r := by omega
        rw [h6, sub_self]
        have := add_nonneg (hq0 x y) (hq0 y x)
        simpa using this
    · rw [h3, sub_self]
      have := add_nonneg (hq0 x y) (hq0 y x)
      simpa using this
    · have h4 : l x = l y + 1 := by omega
      by_cases h5 : l y < r
      · have h6 : min (l y) r = l y := min_eq_left h5.le
        have h7 : min (l x) r = l y + 1 := by omega
        rw [h6, h7, hq h4 h5, hJ y x]
        push_cast
        have := hq0 x y
        nlinarith
      · have h6 : min (l x) r = min (l y) r := by omega
        rw [h6, sub_self]
        have := add_nonneg (hq0 x y) (hq0 y x)
        simpa using this
  have hs : ∑ x, ∑ y, q x y ≤ r * A := by
    have h1 : ∑ x, ∑ y, q x y = ∑ k ∈ Finset.range r, layerCoupling J l k := by
      calc ∑ x, ∑ y, q x y = ∑ x, ∑ k ∈ Finset.range r, ∑ y,
            (if l x = k ∧ l y = k + 1 then J x y else 0) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [h1]
    exact (Finset.sum_le_card_nsmul _ _ A fun k hk => hA k (Finset.mem_range.mp hk)).trans_eq
      (by simp)
  have h1 : ∑ x, ∑ y, (q x y + q y x) / (r:ℝ) ^ 2 = 2 * (∑ x, ∑ y, q x y) / (r:ℝ) ^ 2 := by
    simp only [← Finset.sum_div, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun x y => q y x), two_mul]
  have h2 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hp x y
  rw [h1] at h2
  calc energyOfRate J _ ≤ 2 * (∑ x, ∑ y, q x y) / (r:ℝ) ^ 2 / 2 :=
        div_le_div_of_nonneg_right h2 zero_le_two
    _ = (∑ x, ∑ y, q x y) / (r:ℝ) ^ 2 := by ring
    _ ≤ r * A / (r:ℝ) ^ 2 := div_le_div_of_nonneg_right hs (by positivity)
    _ = A / r := by field_simp

variable [DecidableEq V]

/-- The second moment of a prediction across `r` layers. -/
theorem overlap_le_collar (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (he : ‖e‖ = 1)
    (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0) (hh : ∀ x, ⟪e, h x⟫_ℝ = 0) {S : Finset V} {t : V → ℝ}
    (ht : ∀ x, 0 ≤ t x) (htb : ∀ x, t x ≤ ⟪f, h x⟫_ℝ) {l : V → ℕ}
    (hl : ∀ x y, J x y ≠ 0 → l y ≤ l x + 1) (hlS : ∀ x ∈ S, l x = 0) {r : ℕ} (hr : 0 < r)
    (hlt : ∀ x, t x ≠ 0 → r ≤ l x) {A : ℝ} (hA : ∀ k < r, layerCoupling J l k ≤ A) :
    overlap J h S (probe e t) (probe e t) ≤ A / r := by
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  refine (overlap_le_energy hJ he hf hef hh hJ0 ht htb (fun x hx => ?_) (fun x => by positivity)
    fun x hx => ?_).trans (energyOfRate_ramp_le hJ hJ0 hl hr hA)
  · simp [hlS x hx]
  · rw [min_eq_right (hlt x hx), div_self hr'.ne']

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
