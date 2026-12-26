module

public import Mathlib.Analysis.Subadditive
import Mathlib.Tactic.Linarith

/-! A sequence with a bounded additive defect has a single slope
with the same error at every length. Compare the two candidate slopes
at their common multiple before separating the lower and upper bounds. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log

private theorem multiple_le {f : ℕ → ℝ} (hf : Subadditive f) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    f (n*m) ≤ (n:ℝ) * f m := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    simpa only [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul] using hf.apply_mul_add_le n m m

/-- The length-zero bound follows from the same additive defect. -/
theorem slope_of_defect {s : ℕ → ℝ} {C : ℝ}
    (h : ∀ m n, |s (m+n) - s m - s n| ≤ C) :
    ∃ p : ℝ, ∀ m : ℕ, |s m - p * m| ≤ C := by
  have hC := (abs_nonneg _).trans (h 0 0)
  have hu : Subadditive (fun n => s n + C) := by
    intro m n
    linarith only [(abs_le.mp (h m n)).2]
  have hl : Subadditive (fun n => C - s n) := by
    intro m n
    linarith only [(abs_le.mp (h m n)).1]
  let bounds (b : ℝ) := (fun m : ℕ => (s m + b) / m) '' Set.Ioi 0
  have hn (b : ℝ) : (bounds b).Nonempty := ⟨_,1,Set.mem_Ioi.mpr zero_lt_one,rfl⟩
  have hsep : ∀ x ∈ bounds (-C), ∀ y ∈ bounds C, x ≤ y := by
    rintro _ ⟨m,hm,rfl⟩ _ ⟨n,hn,rfl⟩
    change 0 < m at hm
    change 0 < n at hn
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)]
    have h₁ := multiple_le hl hn m
    rw [Nat.mul_comm] at h₁
    linarith only [hC,h₁,multiple_le hu hm n]
  obtain ⟨p,hlo,hhi⟩ := exists_between_of_forall_le (hn (-C)) (hn C) hsep
  refine ⟨p,fun m => ?_⟩
  by_cases hm : m = 0
  · subst m
    simpa using h 0 0
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have ha := (div_le_iff₀ hp).mp (hlo (a := (s m + -C) / m) ⟨m,Nat.pos_of_ne_zero hm,rfl⟩)
  have hb := (le_div_iff₀ hp).mp (hhi (a := (s m + C) / m) ⟨m,Nat.pos_of_ne_zero hm,rfl⟩)
  exact abs_le.mpr ⟨by linarith only [hb],by linarith only [ha]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log
