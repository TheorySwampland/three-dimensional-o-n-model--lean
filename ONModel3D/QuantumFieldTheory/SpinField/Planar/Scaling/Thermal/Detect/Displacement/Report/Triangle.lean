module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Single

/-!
# A two-term bound for projection errors in sixth moment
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

theorem through {Z : Observable} (hX : IsBoundedObservable X)
    (hY : IsBoundedObservable Y) (hZ : IsBoundedObservable Z)
    (r : ℕ) :
    moment β r (X-Z) ≤ 32 * (moment β r (X-Y) + moment β r (Y-Z)) := by
  have h (σ : SpinConfiguration 2) :
      |(X-Z) σ| ≤ 1 * (|(X-Y) σ| + |(Y-Z) σ|) := by
    simp only [Pi.sub_apply, one_mul]
    exact abs_sub_le _ _ _
  simpa only [one_pow,one_mul] using
    sixth_triangle zero_le_one (hX.sub hY) (hY.sub hZ) (hX.sub hZ) h (freeCube β (2*r))

theorem half_le {Z : Observable} (hX : IsBoundedObservable X)
    (hY : IsBoundedObservable Y) (hZ : IsBoundedObservable Z)
    (h : ∀ σ, |Z σ| ≤ 1/2 * (|X σ| + |Y σ|))
    (hs : moment β r Y = moment β r X) :
    moment β r Z ≤ moment β r X := by
  refine (sixth_triangle (by norm_num) hX hY hZ h (freeCube β (2*r))).trans_eq ?_
  change (1/2:ℝ)^6 * 32 * (moment β r X + moment β r Y) = moment β r X
  rw [hs]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report
end
