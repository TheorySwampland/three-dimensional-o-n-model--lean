module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Step
import Mathlib.Analysis.SpecificLimits.Basic

/-! A fixed moment order makes the clipping error summable over
dyadic scales. The placement error satisfies the same bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

def heightBound (δ : ℝ) (j : ℕ) : ℝ := fraction j ^ (-(3+δ/4))

theorem choose_power {δ : ℝ} (hd : 0 < δ) :
    ∃ p : ℕ, 1 ≤ p ∧ ∀ j : ℕ,
      (fraction j ^ (-(3+δ/8))) ^ p / (heightBound δ j) ^ (p-1) ≤
        fraction j ^ (δ/4) := by
  obtain ⟨q,hq⟩ := exists_nat_ge ((24:ℝ)/δ + 3)
  have hl : 24 ≤ ((q:ℝ)-3)*δ :=
    (div_le_iff₀ hd).mp (by linarith only [hq])
  refine ⟨q+1,by omega,fun j => ?_⟩
  have hf := fraction_pos j
  rw [heightBound,show q+1-1 = q by omega,
    ← Real.rpow_mul_natCast hf.le,← Real.rpow_mul_natCast hf.le,← Real.rpow_sub hf,
    Nat.cast_add,Nat.cast_one]
  apply Real.rpow_le_rpow_of_exponent_ge hf (fraction_le j)
  nlinarith only [hl]

theorem place_bound {δ B x : ℝ} (hB : 1 ≤ B) {j : ℕ}
    (hx : x ≤ fraction j ^ (3+δ/2)) :
    heightBound δ j * (B*x) + fraction j ^ (δ/4) ≤ (B+1)*fraction j ^ (δ/4) := by
  have hf := fraction_pos j
  calc
    _ ≤ heightBound δ j * (B * fraction j ^ (3+δ/2)) + fraction j ^ (δ/4) :=
      add_le_add_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hx (zero_le_one.trans hB))
        (show 0 ≤ heightBound δ j from Real.rpow_nonneg hf.le _)) _
    _ = _ := by
      rw [heightBound,mul_left_comm (fraction j ^ (-(3+δ/4))) B,← Real.rpow_add hf,
        show -(3+δ/4)+(3+δ/2) = δ/4 by ring]
      ring

theorem summable_error {δ : ℝ} (hd : 0 < δ) (B : ℝ) :
    Summable (fun j => (B+1) * fraction j ^ (δ/4)) := by
  let r : ℝ := ((2:ℝ)⁻¹) ^ (δ/4)
  have hbase : 0 ≤ (2:ℝ)⁻¹ := by norm_num
  have hr₀ : 0 ≤ r := Real.rpow_nonneg hbase _
  have hr₁ : r < 1 := by
    have hr := Real.rpow_lt_rpow hbase (by norm_num : (2:ℝ)⁻¹ < 1) (by positivity : 0 < δ/4)
    simpa only [r,Real.one_rpow] using hr
  refine ((summable_geometric_of_lt_one hr₀ hr₁).mul_left (B+1)).congr fun j => ?_
  dsimp only [r,fraction]
  rw [← inv_pow,← Real.rpow_mul_natCast hbase,← Real.rpow_natCast_mul hbase,
    mul_comm (δ/4) (j:ℝ)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
