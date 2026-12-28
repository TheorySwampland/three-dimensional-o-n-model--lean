module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallGeometry

/-!
# Replacing an inner test by its conditional mean on a wall
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open QFTInfra.LatticeMaximalCorrelation (Normal)
open StatisticalMechanics (updateLaw free_isGibbs)

/-- Inner prediction on the one-site boundary of the radius-r box. -/
def wall (r : ℕ) (X : Observable) := gibbsAverage (box (r-1)) X

theorem support (hX : Measurable X) (hr : 0 < r)
    (hs : DependsOn X (box r : Set Site)) : DependsOn (wall r X) (box r : Set Site) :=
  (wall_dependsOn hr hX hs).mono (Finset.coe_subset.mpr Finset.sdiff_subset)

theorem estimate {M : ℝ} (r : ℕ) (h : ∀ σ, |X σ| ≤ M) (σ : SpinConfiguration 2) :
    |wall r X σ| ≤ M := by
  simpa only [wall, gibbsAverage, probReal_univ, mul_one, Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (f := X) (μ := (updateLaw betaChi (box (r-1)) σ).toMeasure)
      (C := M) (Filter.Eventually.of_forall fun τ => (Real.norm_eq_abs (X τ)).le.trans (h τ))

private theorem reflect_comm (hν : IsFreeBoundaryState betaChi ν)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (s : ℕ) :
    (∫ σ, X σ * Y (σ ∘ axis.mirror (2*s)) ∂ν.toMeasure) =
      ∫ σ, Y σ * X (σ ∘ axis.mirror (2*s)) ∂ν.toMeasure := by
  have hp := axis.mirror_preserving (Threshold.reflected hν).1 (2*s)
  have hm : Measurable (fun σ => X σ * Y (σ ∘ axis.mirror (2*s))) :=
    hX.1.mul (hY.1.comp hp.measurable)
  rw [← Transfer.invariant hp hm]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have he : (σ ∘ axis.mirror (2*s)) ∘ axis.mirror (2*s) = σ :=
    funext fun u => congrArg σ (axis.mirror_involutive (2*s) u)
  dsimp only
  rw [he,mul_comm]

private theorem reflect_wall (hν : IsFreeBoundaryState betaChi ν)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (hy : DependsOn Y (box r : Set Site)) (hr : 0 < r) (hs : r ≤ s) :
    (∫ σ, wall r X σ * Y (σ ∘ axis.mirror (2*s)) ∂ν.toMeasure) =
      ∫ σ, X σ * Y (σ ∘ axis.mirror (2*s)) ∂ν.toMeasure := by
  have hm : IsBoundedObservable (fun σ => Y (σ ∘ axis.mirror (2*s))) := by
    obtain ⟨C,hC⟩ := hY.2
    have hp := axis.mirror_preserving (Threshold.reflected hν).1 (2*s)
    exact ⟨hY.1.comp hp.measurable,C,fun _ => hC _⟩
  refine integral_gibbsAverage_mul (free_isGibbs hν) hX hm ?_
  intro σ η
  apply hy
  intro x hx
  have hn : axis.mirror (2*(s:ℤ)) x ∉ box (r-1) := by
    intro hu
    have hg := coord_le hu 2
    rw [axis, Normal.axis_mirror, QFTInfra.LatticeMaximalCorrelation.axisReflection,
      Function.update_self] at hg
    have := coord_le hx 2
    omega
  simp only [Function.comp_apply, fillRegion, dite_eq_right hn]

/-- Both copies can be resampled up to a mirror through the outer wall. -/
theorem mirror_wall (hν : IsFreeBoundaryState betaChi ν) (hX : IsBoundedObservable X)
    (hx : DependsOn X (box r : Set Site)) (hr : 0 < r) (hs : r ≤ s) :
    mirror ν (wall r X) s = mirror ν X s := by
  have hW : IsBoundedObservable (wall r X) := hX.gibbsAverage _
  have h := reflect_wall hν hX hW (support hX.1 hr hx) hr hs
  rw [reflect_comm hν hX hW s, reflect_wall hν hX hX hx hr hs] at h
  simp only [axis, Normal.axis_mirror] at h
  exact congrArg Real.sqrt h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
