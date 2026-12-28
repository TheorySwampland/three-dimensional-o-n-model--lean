module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial.Deletion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Ambient

/-! The outer Gibbs update can first read the smaller wall. A
one-sided free-volume comparison then bounds its first absolute
moment by the shifted-back free-cube prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Stress.Fixed
open Stress.Fixed.Shell (mirror mirror_nonneg)
open Plan.Scale (State Growth)
open Stress.Fixed.Construction (prediction_wall freeCube wall_dependsOn cubeWall)
open Stress.Fixed.Construction.WallGate (Cost shifted_integral)
open Relay.Collar (localLaw dominates_box)
open LayerBridge.Surface (Updates)

variable {n d : ℕ} {o : Site} {F : Observable} {C : ℝ}

theorem local_update (o : Site) (hd : 1 ≤ d) :
    Updates betaChi (move o (box d)) (localLaw o d) := by
  have h : neighborhood (move o (box d)) ⊆ move o (box (128*d)) :=
    (Prediction.surround o _).trans (Relay.cube_inside o (by omega))
  exact (Relay.FreeExterior.finite (Finset.Subset.refl _) XY.aligned).region h _
    (Finset.Subset.refl _)

theorem free_shift (hF : Continuous F) (hf : DependsOn F (box n : Set Site)) (o : Site) :
    (∫ σ, |F (shift o σ)| ∂(XY.freeLaw betaChi (move o (box (4*n)))).toMeasure) =
      ∫ σ, |F σ| ∂(freeCube n).toMeasure := by
  have hd : DependsOn (fun σ => |F (shift o σ)|) (move o (box (4*n)) : Set Site) :=
    fun _ _ h => congrArg abs (shift_dependsOn (dependsOn_box_mono (by omega) hf) o h)
  have hc := (hF.comp (continuous_shift o)).abs
  exact (Spatial.free_integral hc hd).trans (shifted_integral hF.measurable.abs o _)

theorem exterior (hn : 2 ≤ n) (hd : n ≤ d) (hc : 0 < C)
    (h : Cost betaChi (box (4*n)) (box n) (cubeWall (4*n)) C)
    (hF : IsBoundedObservable F) (hf : DependsOn F (box (n-1) : Set Site)) (o : Site) :
    (∫ σ, |gibbsAverage (move o (box d)) (F ∘ shift o) σ|
      ∂(localLaw o d).toMeasure) ≤ C * prediction F n := by
  have hA : move o (box (n-1)) ⊆ move o (box d) := Relay.cube_inside o (by omega)
  have hB : move o (box (4*n)) ⊆ move o (box (128*d)) := Relay.cube_inside o (by omega)
  have hdom := dominates_box (by omega : 1 ≤ n) hc h (Relay.FreeExterior.finite hB XY.aligned)
  have hY := Stress.Fixed.Shell.continuous_gibbsAverage hF hf
  have hy : DependsOn (gibbsAverage (box (n-1)) F) (box n : Set Site) :=
    (wall_dependsOn (by omega : 1 ≤ n) hF.1
      (dependsOn_box_mono (Nat.sub_le ..) hf)).mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  refine (nested (F := F ∘ shift o) (local_update o (by omega : 1 ≤ d)) hA (hF.translate o)).trans ?_
  rw [← gibbsAverage_shift hF.1,prediction_wall hF.1,← free_shift hY hy o]
  exact hdom _ (hY.comp (continuous_shift o)).abs (fun _ => abs_nonneg _)
    (fun _ _ h => congrArg abs (shift_dependsOn hy o h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing
end
