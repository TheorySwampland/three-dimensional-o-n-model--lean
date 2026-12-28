module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Projection.Membership
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Free

/-!
# Projection contracts the free-cube sixth moment
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

namespace Projection

open Fold
open StatisticalMechanics.PhaseDiagram (rotateConfig)

variable {n : ℕ}

theorem rotate_bounded (j : Fin 2) (hb : IsBoundedObservable X) :
    IsBoundedObservable (X ∘ rotateConfig (Fold.reflect j)) := by
  obtain ⟨hm,C,hC⟩ := hb
  exact ⟨hm.comp (rotateConfig (Fold.reflect j)).measurable,C,fun _ => hC _⟩

theorem average_bounded (j : Fin 2) (hb : IsBoundedObservable X) :
    IsBoundedObservable (Fold.average j X) :=
  (hb.add (rotate_bounded j hb)).smul _

theorem average_support (j : Fin 2) (hs : DependsOn X (box r : Set Site)) :
    DependsOn (Fold.average j X) (box r : Set Site) := by
  intro σ τ h
  have he : X (rotateConfig (Fold.reflect j) σ) = X (rotateConfig (Fold.reflect j) τ) := by
    apply hs
    exact fun x hx => congrArg (StatisticalMechanics.PhaseDiagram.rotatePoint _) (h x hx)
  simp only [Fold.average, Pi.smul_apply, Pi.add_apply, Function.comp_apply, hs h, he]

theorem rotate_moment (j : Fin 2) (hb : IsBoundedObservable X)
    (hs : DependsOn X (box r : Set Site)) :
    moment r (X ∘ rotateConfig (Fold.reflect j)) = moment r X := by
  refine integral_freeCube_rotate (bounded_pow hb 6).1 ?_ (Fold.reflect j)
  exact fun _ _ h => congrArg (fun z : ℝ => |z|^6)
    ((dependsOn_box_mono (by omega : r ≤ 2*r) hs) h)

theorem average_moment (j : Fin 2) (hb : IsBoundedObservable X)
    (hs : DependsOn X (box r : Set Site)) :
    moment r (Fold.average j X) ≤ moment r X := by
  refine half_le hb (rotate_bounded j hb) (average_bounded j hb) ?_ (rotate_moment j hb hs)
  intro σ
  rw [Fold.average, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2),
    Pi.add_apply]
  exact mul_le_mul_of_nonneg_left (abs_add_le ..) (by norm_num)

theorem flip_moment (r : ℕ) (hb : IsBoundedObservable X) :
    moment r (Fold.flip X) = moment r X := by
  unfold Fold.flip
  rw [show M = _ from (Parity.axial 0).reindex]
  exact integral_signedPermutation (freeCube_cubic (2*r)) (Equiv.refl _)
    (fun i => !((Parity.axial 0).flip i)) (bounded_pow hb 6).1

theorem skew_moment (r : ℕ) (hb : IsBoundedObservable X) :
    moment r ((1/2:ℝ) • Fold.skew X) ≤ moment r X := by
  have hf : IsBoundedObservable (Fold.flip X) := hb.reindex M
  refine half_le hb hf ((hb.sub hf).smul _) ?_ (flip_moment r hb)
  intro σ
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2),
    Fold.skew, Pi.sub_apply]
  exact mul_le_mul_of_nonneg_left (abs_sub ..) (by norm_num)

theorem project_moment (hb : IsBoundedObservable X)
    (hs : DependsOn X (box r : Set Site)) :
    moment r (Fold.project X) ≤ moment r X :=
  (skew_moment r (average_bounded 1 (average_bounded 0 hb))).trans
    ((average_moment 1 (average_bounded 0 hb) (average_support 0 hs)).trans
      (average_moment 0 hb hs))

end Projection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
