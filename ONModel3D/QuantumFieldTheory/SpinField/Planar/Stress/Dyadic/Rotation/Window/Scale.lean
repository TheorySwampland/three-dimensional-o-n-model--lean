module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth

/-! # Comparing the actual units of windows of different widths -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

open Grid (normalization)
variable {ν : Law} {R ℓ : ℝ}

def inflation : ℝ := Real.sqrt (8 * (1 + 16 * slidingConstant))

theorem inflation_pos : 0 < inflation := by
  have := slidingConstant_pos
  unfold inflation
  positivity

private theorem boxSum_le (hν : IsFreeBoundaryState betaChi ν) {m n : ℕ}
    (hm : 0 < m) (hn : (n:ℝ) ≤ 4 * (m:ℝ)) :
    boxSum ν n ≤ (1 + 16 * slidingConstant) * boxSum ν m := by
  have hs := slidingConstant_pos
  have hb := Threshold.boxSum_pos hν m
  rcases le_total m n with h | h
  · have hp : (0:ℝ) < n := by exact_mod_cast hm.trans_le h
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have hx := (div_le_iff₀ (sq_pos_of_pos hp)).mp (Threshold.boxSum_scale hν hm h)
    refine hx.trans ?_
    calc
      _ ≤ slidingConstant * (boxSum ν m / (m:ℝ)^2) * (4 * (m:ℝ))^2 := by gcongr
      _ = (16 * slidingConstant) * boxSum ν m := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hb.le
  · exact (Threshold.boxSum_mono hν h).trans
      (le_mul_of_one_le_left hb.le (le_add_of_nonneg_right (by positivity)))

theorem normalization_pos (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R) :
    0 < normalization ν R :=
  inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (pow_pos hR _) (Threshold.boxSum_pos hν _)))

def factor (ν : Law) (R ℓ : ℝ) : ℝ := normalization ν ℓ / normalization ν R

theorem factor_pos (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R) (hℓ : 0 < ℓ) :
    0 < factor ν R ℓ := div_pos (normalization_pos hν hℓ) (normalization_pos hν hR)

/-- No limiting ratio is needed: all windows at least half as large as
the reference length have a uniform upper bound in that reference unit. -/
theorem factor_le (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hℓ : 4 ≤ ℓ) (hr : R ≤ 2 * ℓ) : factor ν R ℓ ≤ inflation := by
  have hm : 0 < 2 * ⌊ℓ⌋₊ := by
    have ha := Nat.le_floor (show (4:ℕ) ≤ ℓ by simpa only [Nat.cast_ofNat] using hℓ)
    omega
  have hs := slidingConstant_pos
  have hpos : 0 < ℓ := by linarith
  have hb := Threshold.boxSum_pos hν (2 * ⌊ℓ⌋₊)
  have ht : 0 < ℓ ^ 3 * boxSum ν (2 * ⌊ℓ⌋₊) := by positivity
  have hm' : ((2*⌊R⌋₊:ℕ):ℝ) ≤ 4 * ((2*⌊ℓ⌋₊:ℕ):ℝ) := by
    push_cast
    linarith [Nat.floor_le hR.le, Nat.lt_floor_add_one ℓ]
  have he := mul_le_mul (pow_le_pow_left₀ hR.le hr 3)
    (boxSum_le hν hm hm') (Threshold.boxSum_pos hν _).le (by positivity)
  rw [factor, normalization, normalization, inv_div_inv, div_le_iff₀ (Real.sqrt_pos.mpr ht),
    inflation, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (he.trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
