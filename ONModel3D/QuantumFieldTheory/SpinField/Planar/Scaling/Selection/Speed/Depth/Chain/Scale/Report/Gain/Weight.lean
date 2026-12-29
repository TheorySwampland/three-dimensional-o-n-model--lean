module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Distance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Changing the polynomial box weight and comparing the two logarithmic windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Reference

theorem distance_antitone {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (k : ℕ) {a b : ℕ} (hab : a ≤ b) (p q : Letters A) :
    distance k b p q ≤ distance k a p q := by
  apply ciSup_le
  intro n
  calc
    term k b p q n ≤ term k a p q n := by
      have hbase : (1 : ℝ) ≤ 1 + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg (record_bounds k p q (box n)).1 _)
        (by positivity) (pow_le_pow_right₀ hbase hab)
    _ ≤ distance k a p q := le_ciSup (bounded k a p q) n

theorem root {d H τ σ : ℝ} (hH : 0 < H) (hd : 0 < d) (hd' : d ≤ 1)
    (h₂ : H ^ 2 ≤ d) (hs : 0 < σ) (he : 2 * σ ≤ τ) : H ^ τ ≤ d ^ σ := by
  have hH₁ : H ≤ 1 := (sq_le_sq₀ hH.le zero_le_one).mp (by simpa only [one_pow] using h₂.trans hd')
  calc
    H ^ τ ≤ H ^ (2 * σ : ℝ) := Real.rpow_le_rpow_of_exponent_ge hH hH₁ he
    _ = (H ^ 2) ^ σ := by rw [Real.rpow_mul hH.le, Real.rpow_two]
    _ ≤ d ^ σ := (Real.rpow_le_rpow_iff (sq_nonneg H) hd.le hs).mpr h₂

theorem time {d H : ℝ} (hH : 0 < H) (h₂ : H ^ 2 ≤ d) :
    1 - Real.log d ≤ 2 * (1 - Real.log H) := by
  have hlog := Real.log_le_log (sq_pos_of_pos hH) h₂
  rw [Real.log_pow, Nat.cast_two] at hlog
  linarith only [hlog]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
