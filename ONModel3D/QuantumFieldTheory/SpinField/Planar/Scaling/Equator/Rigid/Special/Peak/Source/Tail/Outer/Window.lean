module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Center

/-! Remove a macroscopic neighborhood of the second insertion. Each band
is charged on any volume supporting the band, including volumes cut around
the second guard. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Equator.Quiet.Profile
open Insertion (Frame PositiveSource CompactSource)
open Price (Paid)

variable {F : Frame} {f : Point 2 → ℝ} {z : Site} {X Y : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {B M J L P k w R p C : ℝ}

namespace Outer

variable {s t : ℝ}

def hole (R : ℝ) := R/10^8

def index (F : Frame) (R : ℝ) := Count.inner (exp F.t) (hole R)

def field (F : Frame) (R : ℝ) (z : Site) (f : Point 2 → ℝ) :=
  F.blank (hole R) z f

structure Window (F : Frame) (R : ℝ) (z : Site) (f : Point 2 → ℝ) (X Y : Observable)
    (B M J L P : ℝ) : Prop where
  source : PositiveSource f B
  mass : F.mass f ≤ J
  large : 1 ≤ J
  unit : 1 ≤ L
  paid : ∀ s ≥ (1:ℝ), Paid (F.region 0 (1/10^9))
    (F.site (F.removed s 0 (field F R z f))) X M
  band : ∀ s ≥ (1:ℝ), ∀ w ∈ Icc s (2*s), ∀ D,
    F.CoversField (F.band s w 0 (field F R z f)) D →
    Price.mean D (F.site (F.removed s 0 (field F R z f)))
      (fun σ => |F.weight (F.band s w 0 (field F R z f)) σ - 1|) ≤ L*s^(-5/4:ℝ)
  distant : Distant F R Y P
  support : DependsOn Y (box (index F R) : Set Site)
  price : prediction Y (index F R) ≤ P

def Estimate (ν : ProbabilityMeasure (SpinConfiguration 2)) (p C R₀ : ℝ) : Prop :=
  ∀ ⦃F : Frame⦄, F.ν = ν → F.ρ ∈ Ioc (0:ℝ) (1/10^10) → R₀ ≤ exp F.t →
    ∀ (z : Site), let R := ‖F.position z‖
    R₀ ≤ R → ∀ ⦃f X Y B M J L P⦄, Window F R z f X Y B M J L P →
      |Expansion.raw F (F.blank (R/10^8) z f) (X * shift z Y)| ≤ C*M*J*L*P*R^(-p)

end Outer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
