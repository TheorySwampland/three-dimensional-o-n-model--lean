module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Children
import Mathlib.Tactic.Ring

/-! Attach the physical volume after grouping all children. An arbitrary common scalar normalization stays on both sides of the one-cell estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Finset WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open scoped Classical

variable {m k h : ℕ} {W : ↥(box m) → Direction} {P : Direction} {M : ℝ}

theorem cell_average (hx : testNorm k 1 ((∑ c, W c) - P) ≤ M)
    (hh : h ≤ k) (A : Direction) (r : ℝ) :
    |(∑ c, coeff h (C (((width m:ℝ) * r)^3) * (A * W c))) -
      Fintype.card (↥(box m)) * coeff h (C (r^3) * (A * P))| ≤
      Fintype.card (↥(box m)) * (|r^3| * testNorm k 1 A * M) := by
  have hcard : (Fintype.card (↥(box m)):ℝ) = (width m:ℝ)^3 := by
    rw [Fintype.card_coe,box_card,Nat.cast_pow]
    rfl
  have hm : |coeff h (A * ((∑ c, W c) - P))| ≤ testNorm k 1 A * M := by
    refine le_trans ?_ ((map_mul_le_mul (testNorm k 1) A ((∑ c, W c) - P)).trans
      (mul_le_mul_of_nonneg_left hx (apply_nonneg ..)))
    simpa only [realNorm_eq,abs_one,one_pow,mul_one] using
      coeff_le_radius realNorm k 1 hh (A * ((∑ c, W c) - P))
  have he :
      (∑ c, coeff h (C (((width m:ℝ) * r)^3) * (A * W c))) -
        Fintype.card (↥(box m)) * coeff h (C (r^3) * (A * P)) =
      Fintype.card (↥(box m)) * (r^3 * coeff h (A * ((∑ c, W c) - P))) := by
    simp only [coeff_C_mul,hcard,mul_pow,mul_sub,mul_sum,map_sub,map_sum,mul_assoc]
  rw [he,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [mul_assoc |r^3|]
  exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
