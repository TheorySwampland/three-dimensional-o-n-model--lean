module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Ledger
import Mathlib.Tactic.Positivity

/-! At the pivot of the price layer there are no earlier physical
queries. The remaining depth depends only on the price count. -/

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

def budget (g : Menu ξ m n η χ c) (N : ℕ) :=
  (g.grant (l := (1/2:ℝ)^N) (r := (3/2:ℝ)^N) (by positivity) (by positivity)
    1 g.width 0).choose

theorem available (g : Menu ξ m n η χ c) (N : ℕ) :
    Grant ξ g.r₀ (Frontier.Letter.Physical.loss c) χ g.error (gain g.R g.s)
      ((1/2:ℝ)^N) ((3/2:ℝ)^N) 1 g.width 0 (budget g N) :=
  (g.grant (l := (1/2:ℝ)^N) (r := (3/2:ℝ)^N) (by positivity) (by positivity)
    1 g.width 0).choose_spec

abbrev room (g : Menu ξ m n η χ c) (a : Scene L ℓ (k+1) v g.R o σ)
    (mask : Issue L n → Prop) :=
  a.room g.d (Zoom.ledger_order a g.step mask k g.d) g.ample

theorem epoch (g : Menu ξ m n η χ c) (a : Scene L ℓ (k+1) v g.R o σ)
    (mask : Issue L n → Prop) :
    Frontier.Letter.Physical.Epoch L (a.dossier g.d mask)
      (Zoom.ledger a g.step mask k g.d) (k+1) k g.d :=
  (Zoom.ledger_order a g.step mask k g.d).epoch_at rfl rfl g.jump.positive

def Compared (g : Menu ξ m s.length η χ c) (r : Rows L B)
    (τ : Balance.Track B ρ J b G) (p : PricesAt B m Z)
    (hξ : IsFreeBoundaryState betaChi ξ) (k v : ℕ) (o : Shield.Lattice.Space) : Prop :=
  ∀ {ℓ : ℕ} {σ : Sensor L}
    (a : Scene L ℓ (k+1) v g.R o σ)
    (mask : Issue L s.length → Prop)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes),
    Tables (s := s) hξ τ r p (room g a mask)
      (epoch g a mask) hz c g.error χ

theorem Compared.fund {g : Menu ξ m s.length η χ c}
    (hh : Compared (s := s) g r τ p hξ k v o)
    (ha : Lattice.Source.Funding ρ r p k g.d g.R g.error)
    (f : Lattice.Source r y k v g.R o σ) (mask : Issue L s.length → Prop)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) :
    Lattice.Source.Fund (s := s) f hξ τ p mask (Zoom.ledger f.scene g.step mask k g.d)
      g.d g.r₀ c g.error χ :=
  ⟨ha,g.cost.le,g.leakage.1.le,g.jump.positive,g.ample,Zoom.ledger_order f.scene g.step mask k g.d,
    rfl,rfl,hz,hh f.scene mask hz⟩

theorem none_before (a : Scene L ℓ (k+1) v R o σ)
    (h : Choice R (ranks n R) t₀ α δ β) (mask : Issue L n → Prop)
    (I : Finset (Query L n ℓ (k+1) v R o)) :
    (I.filter fun i => (Zoom.ledger a h mask k d).level i < (Zoom.ledger a h mask k d).pivot).card ≤ 0 := by
  apply le_of_eq
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  have he := (mem_filter.mp hi).2
  change (folder h a.positive a.raised mask).level i < k+1-k at he
  have := a.positive_level h mask i
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
