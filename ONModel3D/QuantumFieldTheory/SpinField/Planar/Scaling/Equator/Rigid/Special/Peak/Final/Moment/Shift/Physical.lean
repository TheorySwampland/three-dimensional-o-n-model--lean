module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shift.Pull

/-! Use stationarity for the shifted one-point insertion and its covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Filter Critical NonGaussian MeasureTheory Stress.Fixed Stress.Fixed.Construction
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_shift shift_zero shift_sub shift_smul)
open Kernel.Joint (pull)
open Asymmetric (Decay vacuum)
open Source.Cloud (leg)
open Source.Insertion (cov)

namespace Shift

variable {F : Frame} {f ω : Point 2 → ℝ} {c : Point 2} {B A σ : ℝ} {X Y : Observable}

theorem mean (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : PositiveSource f B) (j : Site) (hx : IsBoundedObservable X) :
    F.mean f (shift j X) = F.mean (pull F j f) X := by
  have hw := Frame.covered_weight hρ (Kernel.Joint.source hf F j).toCompactSource
  have h₁ := Displacement.shift_mean hν hw.1 j
  have h₂ := Displacement.shift_mean (X := X * F.weight (pull F j f)) hν (hx.mul hw).1 j
  rw [product] at h₂
  rw [Frame.mean,Frame.mean,weight F j,Gap.Pressure.tilted,Gap.Pressure.tilted]
  exact congrArg₂ (· / ·) h₂ h₁

theorem one (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : PositiveSource f B)
    (j z : Site) (v : ℝ) (ω : Point 2 → ℝ) :
    F.one v (z+j) f ω = F.one v z (pull F j f) (pull F j ω) := by
  rw [Frame.one,Frame.one,insert]
  exact mean hν hρ hf j
    (Frame.insert_bounded hρ hA (Kernel.Joint.source hf F j).toCompactSource v z _)

theorem covariant (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : PositiveSource f B) (j : Site) (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y) :
    cov F f (shift j X) (shift j Y) = cov F (pull F j f) X Y := by
  rw [Source.Insertion.cov,Source.Insertion.cov,← product,mean (X := X * Y) hν hρ hf j (hx.mul hy),
    mean hν hρ hf j hx,mean hν hρ hf j hy]

theorem pair (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : PositiveSource f B)
    (j : Site) (u v : ℝ) (ω : Point 2 → ℝ) :
    F.pair u v j f ω = F.pair v u (-j) (pull F j f) (pull F j ω) := by
  have h₁ := insert F j (-j) u f ω
  have h₂ := insert F j 0 v f ω
  rw [neg_add_cancel] at h₁
  rw [zero_add] at h₂
  have hb := Frame.insert_bounded hρ hA (Kernel.Joint.source hf F j).toCompactSource
  have he := covariant hν hρ hf j (hb v 0 (pull F j ω)) (hb u (-j) (pull F j ω))
  rw [← h₁,← h₂,Source.Insertion.cov_comm] at he
  exact he

theorem symmetric (hν : IsFreeBoundaryState betaChi F.ν)
    (hA : IsBoundedObservable F.A) (j : Site) : vacuum F (-j) = vacuum F j := by
  have he := Displacement.shift_mean (X := F.A * shift (-j) F.A) hν (hA.mul (hA.translate (-j))).1 j
  rw [product,shift_shift] at he
  rw [add_neg_cancel,shift_zero] at he
  rw [mul_comm _ F.A] at he
  exact he.symm

end Shift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
