module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Joint.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Patch

/-! A centered internal scalar in a field-free observation box depends on a remote source by more than one inverse power of distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel.Remote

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
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (siteAt)
variable {c : Point 2} {j : Site} {L : ℝ}
open Separated (Sparse Thin)
open Source.Expansion renaming raw → rawValue
variable {u v δ T U t : ℝ}

def Target (ν : ProbabilityMeasure (SpinConfiguration 2)) (B δ K C : ℝ) : Prop :=
  ∀ (F : Frame), F.ν = ν → F.ρ ∈ Ioc (0:ℝ) (1/10^10) → K ≤ exp F.t →
    ∀ f, PositiveSource f B → ∀ A ≥ (1:ℝ), ∀ c : Point 2,
      (∀ y, f y ≤ A*(1+‖y-c‖)^(-(17/4:ℝ))) → ∀ R, K*A^C ≤ R →
      10^4*R ≤ 1+‖c‖ → (∀ y, ‖y‖ ≤ R → f y = 0) →
      ∀ X : Observable, IsScalarProbe X → DependsOn X (box (Count.inner (exp F.t) R) : Set Site) →
      (∫ η, X η ∂F.ν.toMeasure) = 0 →
      |rawValue F f X| ≤ K*A^C*R^(-1-δ) * prediction X (Count.inner (exp F.t) R) * F.mass f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel.Remote
end
