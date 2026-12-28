module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Animal.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Variation
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Increment costs in the block exploration

One marked block can pay for fewer than a thousand candidate centers.
The small step reads a single block. The large step reads the whole
four-neighborhood, including the error score that caused the choice.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe

open MeasureTheory Critical NonGaussian Filter
open Gap.Report (Test)

/-- Maximum score expectation for a single-block step. -/
def threshold : ℝ := 1 / 16000

/-- The logarithmic charge for each new mark. -/
def charge : ℝ := threshold / 4000

/-- The logarithmic discount per tested center. -/
def decay : ℝ := 4 * threshold * charge

theorem threshold_pos : 0 < threshold := by norm_num [threshold]
theorem charge_pos : 0 < charge := by norm_num [charge,threshold]
theorem decay_pos : 0 < decay := by norm_num [decay,charge,threshold]

theorem charge_exp : Real.exp charge - 1 ≤ 2 * charge := by
  have h := Real.exp_bound_div_one_sub_of_interval charge_pos.le
    (by norm_num [charge,threshold] : charge < 1)
  refine (sub_le_sub h le_rfl).trans ?_
  norm_num [charge,threshold]

theorem small_step {q : ℝ} (hq : q ≤ threshold) :
    Real.exp (-decay) * (1 + (Real.exp charge - 1) * (2 * q)) ≤ 1 := by
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
  refine le_trans ?_ (Real.add_one_le_exp decay)
  have h : 0 ≤ Real.exp charge - 1 := sub_nonneg.mpr (Real.one_le_exp charge_pos.le)
  have he := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hq zero_le_two) h).trans
    (mul_le_mul_of_nonneg_right charge_exp (mul_nonneg zero_le_two threshold_pos.le))
  unfold decay
  linarith

theorem attenuation {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 2) :
    Real.exp (-u) ≤ 1 - u / 4 := by
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp u) (by linarith : 0 ≤ 1 - u / 4))
  nlinarith

theorem large_step {q : ℝ} (hq : threshold ≤ q) :
    Real.exp (1000 * charge - decay) * (1 - q / 4) ≤ 1 := by
  have ht : 1 - q / 4 ≤ Real.exp (-(threshold / 4)) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_one_iff]
  norm_num [charge,decay,threshold]

theorem growth {m n : ℕ} (h : n ≤ 1000 * m) {z : ℝ} (hz : z ≤ decay * n) :
    Real.exp (decay * n) ≤ Real.exp (charge * m - decay * n - z) := by
  rw [Real.exp_le_exp]
  have he : (n : ℝ) ≤ 1000 * m := by exact_mod_cast h
  unfold decay charge threshold at hz ⊢
  linarith [Nat.cast_nonneg (α := ℝ) n]

def price (m n : ℕ) (z : ℝ) : ℝ := Real.exp (charge * m - decay * n - z)

theorem price_pos (m n : ℕ) (z : ℝ) : 0 < price m n z := Real.exp_pos _

theorem price_same (m n : ℕ) (z : ℝ) :
    price m (n+1) z = price m n z * Real.exp (-decay) := by
  unfold price
  rw [← Real.exp_add,Nat.cast_add,Nat.cast_one]
  congr 1
  ring

theorem price_cross (m n : ℕ) (z : ℝ) :
    price (m+1) (n+1) z = price m (n+1) z * Real.exp charge := by
  unfold price
  rw [← Real.exp_add,Nat.cast_add,Nat.cast_one]
  congr 1
  ring

theorem price_bulk {m m' : ℕ} (hm : m' ≤ m + 1000) (n : ℕ) (z : ℝ)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 2) :
    price m' (n+1) (z+u) ≤
      price m n z * Real.exp (1000 * charge - decay) * (1 - u / 4) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (attenuation hu hu')
    (mul_pos (price_pos m n z) (Real.exp_pos _)).le)
  unfold price
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,Nat.cast_add,Nat.cast_one]
  have he : (m' : ℝ) ≤ m + 1000 := by exact_mod_cast hm
  linarith [mul_le_mul_of_nonneg_left he charge_pos.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe
end
