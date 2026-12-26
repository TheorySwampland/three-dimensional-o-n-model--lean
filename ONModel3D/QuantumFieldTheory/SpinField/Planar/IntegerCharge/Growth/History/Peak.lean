module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The smoothed envelope is a running maximum after adding a linear
tilt. Any maximizing time is itself a record on its full history.
These facts hold for every real tilt, including zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History

open NonGaussian.Budget

variable {f : ℕ → ℝ} {i j : ℕ} {ρ σ c : ℝ}

theorem le_peak (f : ℕ → ℝ) (h : i ≤ j) : f i ≤ peak f j :=
  Finset.le_sup' f (Finset.mem_Iic.mpr h)

theorem peak_le_iff : peak f j ≤ c ↔ ∀ i ≤ j, f i ≤ c := by
  unfold peak
  erw [Finset.sup'_le_iff]
  simp only [Finset.mem_Iic]

theorem peak_mono (f : ℕ → ℝ) : Monotone (peak f) := by
  intro i j hij
  exact peak_le_iff.mpr fun t ht => le_peak f (ht.trans hij)

theorem peak_at (f : ℕ → ℝ) (j : ℕ) : ∃ i ≤ j, peak f j = f i := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.Iic j) ⟨j, Finset.mem_Iic.mpr le_rfl⟩ f
  exact ⟨i, Finset.mem_Iic.mp hi, he⟩

theorem smooth_le_iff :
    smooth f ρ j ≤ c ↔ ∀ i ≤ j, f i - ρ * ((j : ℝ) - i) ≤ c := by
  rw [smooth, sub_le_iff_le_add, peak_le_iff]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  constructor <;> intro h <;> linarith only [h]

theorem le_smooth (f : ℕ → ℝ) (ρ : ℝ) (j : ℕ) : f j ≤ smooth f ρ j := by
  simpa only [sub_self, mul_zero, sub_zero] using
    (smooth_le_iff (f := f) (ρ := ρ) (j := j)).mp le_rfl j le_rfl

theorem smooth_slide (f : ℕ → ℝ) (ρ : ℝ) (h : i ≤ j) :
    smooth f ρ i ≤ smooth f ρ j + ρ * ((j : ℝ) - i) := by
  unfold smooth
  linarith only [peak_mono (fun t => f t + ρ * t) h]

theorem smooth_at (f : ℕ → ℝ) (ρ : ℝ) (j : ℕ) :
    ∃ i ≤ j, IsRecord f (-ρ) i ∧ smooth f ρ j = f i - ρ * ((j : ℝ) - i) := by
  obtain ⟨i, hi, he⟩ := peak_at (fun t => f t + ρ * t) j
  refine ⟨i, hi, ?_, ?_⟩
  · intro t ht
    simpa only [neg_mul, sub_neg_eq_add] using
      (le_peak (fun k => f k + ρ * k) (ht.trans hi)).trans_eq he
  · rw [smooth, he]
    ring

theorem smooth_record (h : IsRecord f (-ρ) j) : smooth f ρ j = f j := by
  refine le_antisymm (smooth_le_iff.mpr fun i hi => ?_) (le_smooth f ρ j)
  linarith only [h i hi]

theorem smooth_anti (f : ℕ → ℝ) (h : ρ ≤ σ) (j : ℕ) : smooth f σ j ≤ smooth f ρ j := by
  refine smooth_le_iff.mpr fun i hi => le_trans ?_ (smooth_le_iff.mp le_rfl i hi)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (Nat.cast_le.mpr hi))) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History
