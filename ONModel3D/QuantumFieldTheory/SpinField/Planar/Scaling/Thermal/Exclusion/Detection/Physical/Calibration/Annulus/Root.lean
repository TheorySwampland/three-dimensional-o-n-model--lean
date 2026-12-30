module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus.Chain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Distant.Law

/-! Distance between the two positive split-law roots on a finite layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus

open Critical (Spacing)
open Filter Finset MeasureTheory
open Equator.Loop.Time.Light (Index Patch)
open Equator.Loop.Time.Light.Wave (rest restrictBits)
open Equator.Plane (Bit sample data)
open Equator.Prior.Square (shannon)
open Planar.Recovery.Plane.Arm
open Planar.Recovery.Plane.Arm.Law (Words bits mass reference root)
open Planar.Recovery.Plane.Arm.Intersection (weight_rest_pos reference_pos mass_pos)
open UniqueCFT.Entropy (cmi cmi_chain)
open scoped Classical Real

variable (a : ℕ → Spacing) {X Y B : Set ℂ} (p : Index)

theorem root_error (h : B ⊆ Y) (hd : Disjoint X Y) :
    ‖(root a X B (hd.mono_right h)).val p - (root a X Y hd).val p‖ ^ 2 ≤
    cmi (shannon (data (sample p.2.1))) (bits a X p)
      (Patch.total p \ (bits a X p ∪ bits a Y p)) (bits a Y p \ bits a B p) := by
  rw [EuclideanSpace.norm_sq_eq,← split_chain a p h hd]
  calc
    _ ≤ ∑ w : Words p, (reference a X B p w *
        Real.log (reference a X B p w / reference a X Y p w) +
          (reference a X Y p w - reference a X B p w)) := by
      refine sum_le_sum fun w _ => ?_
      change ‖(√(reference a X B p w) : ℂ) - (√(reference a X Y p w) : ℂ)‖^2 ≤ _
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact Planar.Recovery.Plane.Hole.Distant.root_bound (Law.reference_nonneg _ _ _ _ _)
        (Law.reference_nonneg _ _ _ _ _) (fun _ => reference_pos ..)
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,Law.sum_reference _ _ _ _ hd,
        Law.sum_reference _ _ _ _ (hd.mono_right h),sub_self,add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus
end
