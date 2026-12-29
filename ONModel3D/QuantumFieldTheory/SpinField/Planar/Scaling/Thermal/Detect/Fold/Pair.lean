module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Fold.Mirror

/-!
# Domination by a pair of uniform windows of opposite colors
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Fold

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Fold
open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open Displacement.Odd

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}

variable {l a b : ℕ}

theorem word_le (hν : Row β ν) (s : ℕ) (i : Fin m → Fin 2)
    {w : Fin m → Site → ℝ} (hw : ∀ j, ∀ x ∈ box r, |w j x| ≤ (n:ℝ)/scale ν r) :
    mirror ν (skew (word r i w)) s ≤
      (2*(n:ℝ))^m * mirror ν (both ν r r (count i 0) (count i 1)) s := by
  have h := (word_compare ν i hw).odd
  have he (c : ℝ) (Z : Observable) : skew (c • Z) = c • skew Z := by
    rw [skew, skew, flip_smul, smul_sub]
  rw [he] at h
  rw [← abs_of_nonneg (by positivity : 0 ≤ (2*(n:ℝ))^m), ← Shell.mirror_smul]
  apply Dominates.mirror_le _ hν
  refine h.enlarge ?_
  rw [both_eq, smul_add, add_sub_cancel_left]
  exact (skew_pair ν le_rfl _ _).smul (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Fold
end
