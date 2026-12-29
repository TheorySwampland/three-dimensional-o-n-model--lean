module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Tip

/-! Integer widths for two nested families of narrow regions.
The endpoint scale is fixed before the strip width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Shell

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open scoped Topology
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)

variable {D S J I : Finset Site} {E : Set Site} {Z : Reading}
    {n m v w : ℕ} {C ε : ℝ}

variable {H L : ℕ} {b : ℝ}

theorem end_scale (hv : 0 < n / ((m+1)*2+1)) :
    (m+1)*(2*(n / ((m+1)*2+1))) + 1 ≤ n := by
  let H := (m+1)*2+1
  exact (Nat.add_le_add_left hv _).trans
    ((show (m+1)*(2*(n/H)) + n/H = H*(n/H) by unfold H; ring).trans_le
      (Nat.mul_div_le n H))

theorem inner_scale (hH : 0 < H) (hL : 4*H ≤ L) (n : ℕ) :
    4*(n/L) ≤ n/H := by
  apply (Nat.le_div_iff_mul_le hH).mpr
  rw [show 4*(n/L)*H = (4*H)*(n/L) by ring]
  exact (Nat.mul_le_mul_right _ hL).trans (Nat.mul_div_le n L)

theorem near_scale (hH : 0 < H) (hv : 0 < n/H) :
    1/(8*(H:ℝ))*(4*(n:ℝ)) ≤ ((n/H:ℕ):ℝ) := by
  have h₁ : H ≤ H*(n/H) := Nat.le_mul_of_pos_right H hv
  have h₂ : n ≤ 2*(H*(n/H)) := by
    have := Nat.mod_lt n hH
    have := Nat.mod_add_div n H
    omega
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have h₃ : (n:ℝ) ≤ 2*((H:ℝ)*((n/H:ℕ):ℝ)) := by exact_mod_cast h₂
  linarith only [h₃]

theorem narrow_scale (hb : 0 < b) (hL : 1 ≤ b*L) (n : ℕ) :
    4*((n/L:ℕ):ℝ) ≤ b*(4*(n:ℝ)) := by
  have h₁ : (L:ℝ) * ((n/L:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n L
  have h₂ := mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α := ℝ) (n/L))
  have h₃ := mul_le_mul_of_nonneg_left h₁ hb.le
  linarith only [h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Shell
end
