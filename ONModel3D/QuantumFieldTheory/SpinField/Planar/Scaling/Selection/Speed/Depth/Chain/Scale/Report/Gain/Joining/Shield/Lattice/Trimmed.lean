module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Trimmed

/-! A single eventual supply of the physical tables on each fixed
annulus suffices for every retained prefix, arbitrary phase set and
extended observation at that radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {m n ℓ N R : ℕ} {L : Layout m}
    {i j : L.Index} {a b : ℕ}

open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root.Block (tile index index_mem mem_tile center)
open Frontier.Letter.Physical (daughter Descends mem_below)
open Layer (Below)
variable {x y z : Site} {r : ℝ} {o : Space}
    {d : ℕ} {t : ↥L.nodes}

open Layer (Sensor Spot Pixel)
variable {σ : Sensor L} {v : ℕ} {p : Issue L n}

open Critical (mem_box_norm)
open Recovery.Layer.Band.Tree (combine index_iff child child_mem offset)
variable {C h : ℕ}

open Layer.Sensor (pins)

open MeasureTheory NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Experiment (Sample Profile Placed Rows PricesAt)
open Frontier.Letter.Physical (restore)

variable {B : Type} [Fintype B] [Nonempty B]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    {ρ : Tier.Route B (Word B m)} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ δ : ℝ} {j k : ℕ} {rows : Rows L B} {y₀ : Profile ν ρ κ δ k}

open History (Disclosure)
open Passage.Cover (Canonical)
open Layer.Spot (Cheap probes reweight)
open Joining.Seed
open Scene (BasePrice)
open Real (exp)
open Frontier.Letter.Physical (Inner rimCost indexDecidable)
attribute [local instance 2000] indexDecidable

variable {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {b₀ : U → B} {J : Word B m → Law U} {G : Balance.Book (Word B m) U}
    {s : List (History.Stage (Word B m × U))} {mask : Issue L s.length → Prop}
    {Z : Finset Site} {τ : Balance.Track B ρ J b₀ G} {price : PricesAt B m Z}
    {hν : IsFreeBoundaryState betaChi ν}
    {δ₀ A c A₀ c₀ δ₁ θ ε : ℝ} {t₀ r₀ : ℕ}
    {u : Query L s.length y₀.scale (h+1) v R o}
    {stage : Option (Fin s.length)} {p₀ : Pixel L}


open Layer (Target Room)
open Scene (marked)
open Frontier.Letter.Physical (Epoch Tables stopDecidable)
attribute [local instance 2000] stopDecidable

variable {χ : ℝ} {i₀ e : ℕ}
namespace Menu

open Filter
open Shield.Lattice.Source (Funding)

variable {ι : Type} {l : Filter ι} {a₀ : ι → Sample B m}
    {K : ι → ℕ → Site → Word B m → Law B}

def Prices (g : Menu ν m n δ χ c) (a₀ : ι → Sample B m) (l : Filter ι)
    (ρ : Tier.Route B (Word B m)) (K : ι → ℕ → Site → Word B m → Law B) : Prop :=
  ∀ᶠ j in l, Funding (L := (a₀ j).layout.grow ((a₀ j).depth+1))
    ρ ((a₀ j).restart ρ.kernel (K j)).rows (a₀ j).prices.atLayer (a₀ j).depth g.d g.R g.error

def Recorded (g : Menu ν m s.length δ χ c) (a₀ : ι → Sample B m) (l : Filter ι)
    (x : ∀ j, Profile ν ρ κ δ (a₀ j).depth)
    (hν : IsFreeBoundaryState betaChi ν)
    (τ : Balance.Track B ρ J b₀ G) (K : ι → ℕ → Site → Word B m → Law B) : Prop :=
  ∀ i z v, g.minimum ≤ v → ∀ᶠ j in l,
    let a := a₀ j
    let L := a.layout.grow (a.depth+1)
    let r := (a.restart ρ.kernel (K j)).rows
    Source (L := L) r (x j) (a.depth+1+i) v g.R (axis 1 z) a.readers.pins →
    Funding (L := L) ρ r a.prices.atLayer a.depth g.d g.R g.error →
    g.bound i v a.layout.leaf.card ≤ a.depth →
    let u := a.restart ρ.kernel (K j)
    ∀ (Q : Ports (u.layout.State B U)) (t : Target u.layout b₀ s (u.depth+1+i) (Trace.window v z) Q),
      t.Outer → ∀ e, 9*e ≤ 8*v →
      Joining.Deep (u.volume τ a.prices hν).experiment.mass Q z e v (Projection.costAt g.speed g.multiplier v)

set_option maxHeartbeats 2600000 in
theorem trimmed (g : Menu ν m s.length δ χ c)
    (x : ∀ j, Profile ν ρ κ δ (a₀ j).depth)
    (hr : ∀ᶠ j in l, Regular ((a₀ j).layout.grow ((a₀ j).depth+1)))
    (hp : g.Prices a₀ l ρ K) (hw : g.Recorded (s := s) a₀ l x hν τ K) :
    Profile.Trimmed a₀ x l hν τ K s g.minimum g.speed g.multiplier := by
  intro i z w v he _ hv
  refine ⟨Experiment.reach m i (cube (axis 1 z) v g.R),g.bound i v,?_⟩
  filter_upwards [hr,hp,hw i z v hv] with j hj h₁ h₂
  intro hu hb
  let a := a₀ j
  let f := Source.ready (o := axis 1 z) (v := v) (R := g.R) g.positive g.large hj hu (K j)
  intro _ Q t ht
  exact h₂ f h₁ hb Q t ht w he

end Menu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
