module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Panel

/-! Keep both the screened tables and their original site coverage on the same growing sample. This retains the full data needed for simultaneous probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset Filter MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Experiment (Sample Profile Layout Rows PricesAt)
open Shield.Layer (Issue Sensor)
open History (Stage Disclosure)
open Passage.Cover (Canonical)
open Frontier.Letter.Physical (indexDecidable stopDecidable)
open Frontier.Letter.Physical.TreeLaw (Rules)
open scoped Classical Topology

attribute [local instance 2000] indexDecidable stopDecidable

variable {m n ℓ N R i j k v h : ℕ} {L : Layout m} {z : Site}
    {B U : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ δ χ c : ℝ} {b₀ : U → B} {J : Word B m → Law U} {G : Balance.Book (Word B m) U}
    {s : List (Stage (Word B m × U))} {τ : Balance.Track B ρ J b₀ G}
    {hν : IsFreeBoundaryState betaChi ν} {g : Menu ν m s.length δ χ c}

namespace Menu

variable {ι : Type} {l : Filter ι} {a : ι → Sample B m} {x : ∀ i, Profile ν ρ κ δ (a i).depth}
    {K : ι → Rules B m}

def Windows (g : Menu ν m s.length δ χ c) (a : ι → Sample B m)
    (l : Filter ι) (hν : IsFreeBoundaryState betaChi ν) (τ : Balance.Track B ρ J b₀ G)
    (K : ι → Rules B m) :=
  ∀ i z v, g.minimum ≤ v → ∀ᶠ j in l,
    let p := a j
    g.Screened (s := s) (p.layout.grow (p.depth+1))
      (p.restart ρ.kernel (K j)).rows τ p.prices.atLayer hν p.depth i v z

structure Supported (g : Menu ν m s.length δ χ c)
    (a : Sample B m) (x : Profile ν ρ κ δ a.depth)
    (hν : IsFreeBoundaryState betaChi ν) (τ : Balance.Track B ρ J b₀ G)
    (K : Rules B m) (i v : ℕ) (z : Site) : Prop where
  source : Source (L := a.layout.grow (a.depth+1)) (a.restart ρ.kernel K).rows x
    (a.depth+1+i) v g.R (axis 1 z) a.readers.pins
  tables : g.Screened (s := s) (a.layout.grow (a.depth+1))
    (a.restart ρ.kernel K).rows τ a.prices.atLayer hν a.depth i v z
  cost : Source.Funding (L := a.layout.grow (a.depth+1)) ρ
    (a.restart ρ.kernel K).rows a.prices.atLayer a.depth g.d g.R g.error
  depth : g.bound i v a.layout.leaf.card ≤ a.depth

def Available (g : Menu ν m s.length δ χ c) (a : ι → Sample B m)
    (x : ∀ j, Profile ν ρ κ δ (a j).depth)
    (l : Filter ι) (hν : IsFreeBoundaryState betaChi ν) (τ : Balance.Track B ρ J b₀ G)
    (K : ι → Rules B m) :=
  ∀ i z v, g.minimum ≤ v → ∀ᶠ j in l,
    g.Supported (s := s) (a j) (x j) hν τ (K j) i v z

theorem available (hw : g.Windows (s := s) a l hν τ K)
    (hx : Profile.Boxes a x l) (hr : ∀ᶠ j in l, Regular ((a j).layout.grow ((a j).depth+1)))
    (hp : g.Prices a l ρ K) :
    g.Available (s := s) a x l hν τ K := by
  intro i z v hv
  filter_upwards [hw i z v hv,hx.ready i (Experiment.reach m i (cube (axis 1 z) v g.R)),
    hx.deep (g.bound i v),hr,hp] with j h₀ h₁ h₂ h₃ h₄
  exact ⟨Source.ready g.positive g.large h₃ h₁ (K j),h₀,h₄,h₂⟩

end Menu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
