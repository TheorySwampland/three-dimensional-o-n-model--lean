module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Record.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Fold.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Projection.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Projection.Membership
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Rotate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Cubic

/-!
# Projection contracts the free-cube sixth moment
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Report
open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

namespace Projection

open Stress.Fixed.Construction.Displacement.Report.Projection

open Fold
open StatisticalMechanics.PhaseDiagram (rotateConfig)

variable {n : ℕ}

theorem rotate_moment (j : Fin 2) (hb : IsBoundedObservable X)
    (hs : DependsOn X (box r : Set Site)) :
    moment β r (X ∘ rotateConfig (Fold.reflect j)) = moment β r X := by
  refine integral_freeCube_rotate (bounded_pow hb 6).1 ?_ (Fold.reflect j)
  exact fun _ _ h => congrArg (fun z : ℝ => |z|^6)
    ((dependsOn_box_mono (by omega : r ≤ 2*r) hs) h)

theorem average_moment (j : Fin 2) (hb : IsBoundedObservable X)
    (hs : DependsOn X (box r : Set Site)) :
    moment β r (Fold.average j X) ≤ moment β r X := by
  refine half_le hb (rotate_bounded j hb) (average_bounded j hb) ?_ (rotate_moment j hb hs)
  intro σ
  rw [Fold.average, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2),
    Pi.add_apply]
  exact mul_le_mul_of_nonneg_left (abs_add_le ..) (by norm_num)

theorem flip_moment (r : ℕ) (hb : IsBoundedObservable X) :
    moment β r (Fold.flip X) = moment β r X := by
  unfold Fold.flip
  rw [show M = _ from (Parity.axial 0).reindex]
  exact integral_signedPermutation (freeCube_cubic (2*r)) (Equiv.refl _)
    (fun i => !((Parity.axial 0).flip i)) (bounded_pow hb 6).1

theorem skew_moment (r : ℕ) (hb : IsBoundedObservable X) :
    moment β r ((1/2:ℝ) • Fold.skew X) ≤ moment β r X := by
  have hf : IsBoundedObservable (Fold.flip X) := hb.reindex M
  refine half_le hb hf ((hb.sub hf).smul _) ?_ (flip_moment r hb)
  intro σ
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2),
    Fold.skew, Pi.sub_apply]
  exact mul_le_mul_of_nonneg_left (abs_sub ..) (by norm_num)

theorem project_moment (hb : IsBoundedObservable X)
    (hs : DependsOn X (box r : Set Site)) :
    moment β r (Fold.project X) ≤ moment β r X :=
  (skew_moment r (average_bounded 1 (average_bounded 0 hb))).trans
    ((average_moment 1 (average_bounded 0 hb) (Report.Projection.average_support 0 hs)).trans
      (average_moment 0 hb hs))

end Projection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report
end
