module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Band.Placement

/-! A centered insertion charged against every truncation and its
coupling to a distant invariant observable. -/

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

def wall (F : Frame) (R : ℝ) := ⌊R*exp F.t/100⌋₊

structure Center (F : Frame) (f : Point 2 → ℝ) (X : Observable) (B M J L : ℝ) : Prop where
  source : PositiveSource f B
  mass : F.mass f ≤ J
  large : 1 ≤ J
  unit : 1 ≤ L
  paid : ∀ k ≥ (1:ℝ), Paid (F.region 0 (1/10^9)) (F.site (F.removed k 0 f)) X M
  band : ∀ k ≥ (1:ℝ), ∀ w ∈ Icc k (2*k), ∀ D, F.bandSites k 0 ⊆ D →
    Price.mean D (F.site (F.removed k 0 f)) (fun σ => |F.weight (F.band k w 0 f) σ - 1|) ≤
      L*k^(-5/4:ℝ)

structure Distant (F : Frame) (R : ℝ) (Y : Observable) (P : ℝ) : Prop where
  invariant : Displacement.Invariant Y
  reading : WallFilter.Reading F.ν (R*exp F.t/200) Y
  price : prediction Y (wall F R) ≤ P

def Central (ν : ProbabilityMeasure (SpinConfiguration 2)) (p C R₀ : ℝ) : Prop :=
  ∀ ⦃F : Frame⦄, F.ν = ν → F.ρ ∈ Ioc (0:ℝ) (1/10^10) → R₀ ≤ exp F.t →
    ∀ (z : Site), let R := ‖F.position z‖
    R₀ ≤ R → ∀ ⦃f X Y B M J L P⦄, Center F f X B M J L → Distant F R Y P →
      |Expansion.raw F (F.removed (R/C) 0 f) (X * shift z Y)| ≤ C*M*J*L*P*R^(-p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
