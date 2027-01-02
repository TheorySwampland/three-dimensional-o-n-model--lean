module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Scale.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Binomial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A polynomial upper bound for each normalized inverse reference in terms of the raw two-point jet and the actual inverse square root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Filter Finset Reference WordJet PowerSeries
open Actual.Ancestor.Shift.Scale (Bounded)
open Profile (base unitSeries rootCost)
open Meet (PositiveScale)
open scoped Classical

variable {X A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype A]
    {p : X → Direction} {k : ℕ} {u : List Signal.Mark} {B D : ℝ}

def fee (k : ℕ) (B D : ℝ) : ℝ :=
  D * ((2 * (1 + (rootCost k * (1 + D^2 * B))^(k+1)))^k * 2)

theorem fee_nonneg (k : ℕ) (hB : 0 ≤ B) (hD : 0 ≤ D) : 0 ≤ fee k B D := by
  have hr : 0 ≤ rootCost k := (by norm_num : (0:ℝ) ≤ 4).trans (Profile.four_le k)
  unfold fee
  positivity

theorem inverse_bound (x : X) (hp : Arm.Graded p) (h₀ : 0 < base p)
    (hd : (Real.sqrt (base p))⁻¹ ≤ D) (hb : testNorm k 1 (p x) ≤ B) :
    testNorm k 1 (reciprocal p x) ≤ fee k B D := by
  have hB := (apply_nonneg ..).trans hb
  have hd' : (base p)⁻¹ ≤ D^2 := by
    have hs := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) hd 2
    rwa [inv_pow,Real.sq_sqrt h₀.le] at hs
  have hu : testNorm k 1 (unitSeries p x) ≤ 1 + D^2*B := by
    rw [unitSeries,ite_eq_right h₀.ne',test_scale,abs_of_pos (inv_pos.mpr h₀)]
    exact (mul_le_mul hd' hb (apply_nonneg ..) (sq_nonneg _)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hr := Profile.root_bound k _ (Profile.unit_zero hp x)
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg D) hB)) hu
  have he : constantCoeff (referenceRoot (unitSeries p x)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,referenceRoot_unit (Profile.unit_zero hp x)]
  have hD : 0 ≤ D := (inv_nonneg.mpr (Real.sqrt_nonneg _)).trans hd
  rw [reciprocal,test_scale,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  refine mul_le_mul hd ((Density.inverse_bound k _ he).trans ?_) (apply_nonneg ..) hD
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg (by norm_num) (add_nonneg zero_le_one (apply_nonneg ..)))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hr) (by norm_num)) _) (by norm_num)

variable {l : Filter ℕ} {a F G : ℕ → ℝ}

theorem fee_bounded (ha : PositiveScale l a) (hf : Bounded l a F) (hg : Bounded l a G)
    (k : ℕ) : Bounded l a (fun s => fee k (F s) (G s)) := by
  have h₁ := Actual.Ancestor.Shift.Scale.constant ha zero_le_one
  have h₂ := Actual.Ancestor.Shift.Scale.constant ha (by norm_num : (0:ℝ) ≤ 2)
  have hr := Actual.Ancestor.Shift.Scale.constant ha
    ((by norm_num : (0:ℝ) ≤ 4).trans (Profile.four_le k))
  have hh := hr.mul (h₁.add ((hg.pow 2).mul hf) ha)
  exact hg.mul (((h₂.mul (h₁.add (hh.pow (k+1)) ha)).pow k).mul h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
