module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Center.Price

/-! A translated compact source core is paired against any bounded observation in a disjoint box at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel.Joint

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

def bounds (F : Frame) (f : Point 2 → ℝ) (c : Point 2) (A p J K C : ℝ) : Prop :=
  let L := 1+‖c‖
  let g := F.removed (L/J) (siteAt F c) f
  let Z := reduced F.ν (F.weight g)
  let i := Count.inner (exp F.t) (L/8)
  let r := screen F (10^12*L)
  (∀ y, ‖y‖ ≤ L/10^6 → g y = 0) ∧
    (∀ y, ‖y-c‖ ≤ L/(10*J) → g y = f y) ∧
    ∀ Y : Observable, IsBoundedObservable Y → DependsOn Y (box i : Set Site) →
      DependsOn (Y*Z) (box r : Set Site) ∧
        prediction (Y*Z) r ≤ K*A^C*L^(-p)*prediction Y i*F.mass g

def Target (ν : ProbabilityMeasure (SpinConfiguration 2)) (B p J K C : ℝ) : Prop :=
  ∀ (F : Frame), F.ν = ν → F.ρ ∈ Ioc (0:ℝ) (1/10^10) → K ≤ exp F.t →
    ∀ f, PositiveSource f B → ∀ A ≥ (1:ℝ), ∀ c : Point 2,
      (∀ y, f y ≤ A*(1+‖y-c‖)^(-(17/4:ℝ))) → K*A^C ≤ 1+‖c‖ → bounds F f c A p J K C

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel.Joint
end
