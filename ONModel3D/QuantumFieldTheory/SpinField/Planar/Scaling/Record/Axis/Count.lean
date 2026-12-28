module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Block

/-! Each increase of the tilted magnetic maximum occurs at a record.
The uniform bound on one dyadic increment therefore turns an
extensive gain of this maximum into a positive lower density of
records. The opposite tilt will be used for the upper exponent. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open Filter NonGaussian.Budget
open IntegerCharge.Growth.History

variable {x : ℕ → ℝ} {p B δ D : ℝ}

private theorem peak_count (hB : 0 < B) (hs : ∀ j : ℕ, x (j+1) - x j ≤ p + B) (n : ℕ) :
    peak (fun j => x j - p * j) n ≤
      x 0 + B * (count {j | IsRecord x p j} 0 (n+1) : ℝ) := by
  let E := {j | IsRecord x p j}
  let f := fun j : ℕ => x j - p * j
  change peak f n ≤ x 0 + B * (count E 0 (n+1) : ℝ)
  induction n with
  | zero =>
    refine peak_le_iff.mpr fun i hi => ?_
    rw [Nat.eq_zero_of_le_zero hi]
    simp only [f,Nat.cast_zero,mul_zero,sub_zero]
    exact le_add_of_nonneg_right (by positivity)
  | succ n ih =>
    rw [← sum_count E (Nat.zero_le (n+1)) (Nat.le_succ _), Nat.cast_add, mul_add, ← add_assoc]
    obtain ⟨j,hj,he⟩ := peak_at f (n+1)
    rw [he]
    rcases Nat.eq_or_lt_of_le hj with h|h
    · subst j
      have hr : n+1 ∈ E := fun i hi => (le_peak f hi).trans_eq he
      have hc : count E (n+1) (n+1+1) = 1 := by
        classical
        simp [count,Nat.Ico_succ_singleton,Finset.filter_singleton,hr]
      rw [hc,Nat.cast_one,mul_one]
      have h₁ := (le_peak f (le_refl n)).trans ih
      simp only [f,Nat.cast_succ] at h₁ ⊢
      linarith only [h₁,hs n]
    · exact ((le_peak f (Nat.le_of_lt_succ h)).trans ih).trans
        (le_add_of_nonneg_right (by positivity))

theorem frequent_of_peak (hB : 0 < B) (hδ : 0 < δ)
    (hs : ∀ j : ℕ, x (j+1) - x j ≤ p + B)
    (hl : ∀ n : ℕ, 1 ≤ n → δ * n - D ≤ peak (fun j => x j - p * j) n) :
    Frequent {j | IsRecord x p j} := by
  refine ⟨(δ/2)/B,by positivity,?_⟩
  have ht := tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((δ + D + x 0) / (δ/2)))
  filter_upwards [ht,eventually_ge_atTop 2] with n hn hn'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := (div_le_iff₀' (half_pos hδ)).mp hn
  rw [div_mul_eq_mul_div,div_le_iff₀' hB,Nat.cast_succ]
  rw [Nat.cast_succ] at h
  linarith only [h, (hl k (by omega)).trans (peak_count hB hs k)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
