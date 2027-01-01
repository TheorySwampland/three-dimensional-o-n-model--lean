module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Center.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Band.Source

/-! A positive field with a concentrated core has a small centered invariant prediction outside its support. The estimate is relative to the actual partition function of that core. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel

open Filter MeasureTheory Real Set Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile
open Insertion (Frame PositiveSource CompactSource)
open Price (Paid)
open Source.Tail
open Source.Tail.Center (Window screen extra)
open Gap.Infinity (reduced reduced_bounded reduced_support reduced_invariant reduced_price reduced_mean)

variable {F : Frame} {f : Point 2 → ℝ} {X Y : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B C D J K M P R p k w : ℝ}
    {n d : ℕ}

def Target (ν : ProbabilityMeasure (SpinConfiguration 2)) (B p J K C : ℝ) : Prop :=
  ∀ (F : Frame), F.ν = ν → F.ρ ∈ Ioc (0:ℝ) (1/10^10) → K ≤ exp F.t →
    ∀ f, PositiveSource f B → ∀ A ≥ (1:ℝ), Band.Thin A f → ∀ R, K*A^C ≤ R →
      let g := F.removed (R/J) 0 f
      prediction (reduced F.ν (F.weight g)) (Count.inner (exp F.t) R) ≤
        K*A^C*R^(-p)*F.mass g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel
end
