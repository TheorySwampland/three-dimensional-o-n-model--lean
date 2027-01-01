module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Measured
import Mathlib.Tactic.Positivity

/-! Insert the restart from the actual sample. Its projected law,
prices, readout and source all refer to that sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout Rows Prices PricesAt Profile)
open Layer.Issue (source)
open Layer (Sensor Spot Pixel)
open NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open History (Disclosure)
open Passage.Cover (Canonical)
open Real (exp)
open Frontier.Letter.Physical (indexDecidable stopDecidable loss Tables)
attribute [local instance 2000] indexDecidable stopDecidable
variable {B U : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m n k ℓ R R₁ v d t₀ r₀ : ℕ} {c χ κ η α δ β H z : ℝ}
    {ξ : ProbabilityMeasure (SpinConfiguration 2)} {ρ : Tier.Route B (Word B m)}
    {s : List (History.Stage (Word B m × U))}
    {b : U → B} {J : Word B m → Law U} {G : Balance.Book (Word B m) U}
    {τ : Balance.Track B ρ J b G} {o : Shield.Lattice.Space} {Z : Finset Site}
    {L : Layout m} {σ : Sensor L} {p : PricesAt B m Z} {r : Rows L B}
    {hξ : IsFreeBoundaryState betaChi ξ} {y : Profile ξ ρ κ η k}

open Joining.Experiment (Sample)
open Recovery.Layer.Band.Tree (combine extent iterate)
variable (hξ : IsFreeBoundaryState betaChi ξ) (τ : Balance.Track B ρ J b G)
    (a : Sample B m) (K : ℕ → Site → Word B m → Law B)
    (p₁ : Profile ξ ρ κ η a.depth)
    (P : Pair ξ m s.length η χ c)
local notation "U₁" => a.restart ρ.kernel K
local notation "F₁" => a.raw ρ.kernel K
local notation "M₁" => (Joining.Experiment.Rows.volume F₁ τ a.prices hξ)
local notation "L₁" => combine (extent m a.depth) p₁.scale

set_option maxHeartbeats 1800000 in
theorem root (hc : Disclosure (b ∘ Prod.snd) s) (hs : Canonical B ρ J s)
    (hv : P.menu.minimum ≤ v)
    (hr : Regular (a.layout.grow (a.depth+1)))
    (h : Profile.Local a p₁ (cube o v P.R))
    (hf : Profile.Ready a p₁ 0 (cube o v P.menu.R))
    (hu : Extract.Plane (F₁) (Recovery.Layer.Band.Tree.iterate (fun _ => ρ.kernel) p₁.sensor a.depth).output 0
      (cube o v P.R))
    (ht : budget P.menu a.layout.leaf.card + P.menu.d ≤ a.depth)
    (ha : Lattice.Source.Funding ρ (U₁).rows a.prices.atLayer a.depth
      P.menu.d P.menu.R P.menu.error)
    (hw : Compared (s := s) P.menu (U₁).rows τ a.prices.atLayer hξ a.depth v o) :
    ∃ σ, ∃ g : Scene a.layout (L₁) 0 v P.R o σ,
      Sensor.Reads σ (F₁) ∧ Products P.k g b s (M₁).weight (M₁).base (P.menu.s/2) := by
  let mask : Issue (a.layout.grow (a.depth+1)) s.length → Prop := fun _ => False
  have hk := shallow P.menu.positive P.menu.large hr hf K
  have hj := hw.fund ha hk mask (fun z hz => (a.layout.priced a.depth z).mpr hz)
  have hf' := hf
  rw [P.radius] at hf'
  have g := ground P.menu.positive P.large hr hf' h
  have h₁ := Port.generated (Λ := (a.layout.grow (a.depth+1)).region)
    (W := (a.layout.grow (a.depth+1)).State B U)
  have h₂ := (U₁).embedding.projects τ a.prices hξ (U₁).separate (U₁).copies (U₁).agrees
  obtain ⟨H',z',hz,hz₀,hz₁⟩ := P.raw
  rw [← radius_eq m p₁.scale a.depth]
  exact ⟨_,g,supported _ _ _,combine_products (s := s) (L := a.layout) (k := a.depth)
    (r := F₁) (p₀ := a.prices) (r₁ := (U₁).rows) (τ := τ) (hξ := hξ)
    P.menu.step P.menu.jump hk hj hc hs hz hz₁ hz₀ P.menu.read (available P.menu _) ht
    g P.step P.radius P.height P.positive P.enough (P.menu.ample_test hv) h₂ P.clean
    (radius_eq ..) p₁.reported hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end

/-! Choose one angular screen before any trial is specified. The
final-depth requirement for a trial only uses its number of prices. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout Rows Prices PricesAt Profile)
open Layer.Issue (source)
open Layer (Sensor Spot Pixel)
open NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open History (Disclosure)
open Passage.Cover (Canonical)
open Real (exp)
open Frontier.Letter.Physical (indexDecidable stopDecidable loss Tables)
attribute [local instance 2000] indexDecidable stopDecidable
variable {B U : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m n k ℓ R R₁ v d t₀ r₀ : ℕ} {c χ κ η α δ β H z : ℝ}
    {ξ : ProbabilityMeasure (SpinConfiguration 2)} {ρ : Tier.Route B (Word B m)}
    {s : List (History.Stage (Word B m × U))}
    {b : U → B} {J : Word B m → Law U} {G : Balance.Book (Word B m) U}
    {τ : Balance.Track B ρ J b G} {o : Shield.Lattice.Space} {Z : Finset Site}
    {L : Layout m} {σ : Sensor L} {p : PricesAt B m Z} {r : Rows L B}
    {hξ : IsFreeBoundaryState betaChi ξ} {y : Profile ξ ρ κ η k}

open Filter
open Joining.Experiment (Sample)
open Shield.Lattice (span)
open Port (start ceiling)
variable {ι : Type} {l : Filter ι} {a : ι → Sample B m}
    (hξ : IsFreeBoundaryState betaChi ξ) (τ : Balance.Track B ρ J b G)
    (K : ι → ℕ → Site → Word B m → Law B)
    (y₁ : ∀ i, Profile ξ ρ κ η (a i).depth)
    (P : Pair ξ m s.length η χ c)

def Funding (P : Pair ξ m n η χ c) (a : ι → Sample B m)
    (ρ : Tier.Route B (Word B m)) (K : ι → ℕ → Site → Word B m → Law B) (l : Filter ι) : Prop :=
  ∀ᶠ i in l, Lattice.Source.Funding ρ ((a i).restart ρ.kernel (K i)).rows
    (a i).prices.atLayer (a i).depth P.menu.d P.menu.R P.menu.error

def Comparisons (P : Pair ξ m s.length η χ c) (a : ι → Sample B m)
    (τ : Balance.Track B ρ J b G) (K : ι → ℕ → Site → Word B m → Law B)
    (hξ : IsFreeBoundaryState betaChi ξ) (l : Filter ι) : Prop :=
  ∀ v, P.menu.minimum ≤ v → ∀ j : Site, ∀ᶠ i in l,
    Compared (s := s) P.menu ((a i).restart ρ.kernel (K i)).rows
      τ (a i).prices.atLayer hξ (a i).depth v (Shield.Lattice.axis 1 j)

def Screen (P : Pair ξ m s.length η χ c) (hξ : IsFreeBoundaryState betaChi ξ)
    (τ : Balance.Track B ρ J b G) (κ : ℝ) (N : ℕ) (H d : ℝ) : Prop :=
  ∀ {ι : Type} {l : Filter ι} {a : ι → Sample B m} (K : ι → ℕ → Site → Word B m → Law B)
    (y : ∀ i, Profile ξ ρ κ η (a i).depth),
    Profile.Boxes a y l → (∀ᶠ i in l, Regular ((a i).layout.grow ((a i).depth+1))) →
    Funding P a ρ K l → Comparisons (s := s) P a τ K hξ l →
    (Profile.model (u := a) hξ K y).Screen τ l N 0 H d

set_option maxHeartbeats 1500000 in
theorem uniform_screen (hc : Disclosure (b ∘ Prod.snd) s) (hs : Canonical B ρ J s) (κ : ℝ) :
    ∃ N, 8 ≤ N ∧ ∃ H > (0:ℝ), ∃ d > (0:ℝ), Screen (s := s) P hξ τ κ N H d := by
  obtain ⟨N,V,hV,t,ht,h⟩ := expenses P.step
  let N₀ := max N P.menu.minimum
  refine ⟨Port.start m N₀,Port.start_large _ _,Port.ceiling m N₀ V t,Port.ceiling_pos hV.le,
    t/8,by positivity,?_⟩
  intro I F a₀ K₀ y₀ hb hr hf hg
  have he := Profile.covers (u := a₀) hξ K₀ y₀ (hb.expands hξ K₀) hb.chart.central
  refine Port.Window.screen (N := N₀) ?_ hV.le ht
  refine window (s := s) P.step hc (fun v hv => h v ((le_max_left ..).trans hv)) ?_
  intro v hv j
  have hv' := (show P.menu.minimum ≤ N₀ from le_max_right ..).trans hv
  let o := Shield.Lattice.axis 1 j
  filter_upwards [hr,hb.chart (cube o v P.R),hb.ready 0 (cube o v P.menu.R),
    he 0 (cube o v P.R),hb.deep (fun z => budget P.menu z + P.menu.d),hf,hg v hv' j]
    with i h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact root (s := s) hξ τ (a₀ i) (K₀ i) (y₀ i) P hc hs hv' h₁ h₂ h₃ h₄ h₅ h₆ h₇

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
