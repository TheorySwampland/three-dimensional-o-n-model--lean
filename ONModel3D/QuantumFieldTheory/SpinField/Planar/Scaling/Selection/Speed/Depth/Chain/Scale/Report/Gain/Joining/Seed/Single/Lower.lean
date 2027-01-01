module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Tests

/-! Every relevant request is a batch with at least one mark. Since
all levels are at least one, only the magnetic comparison occurs. -/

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

open Filter Critical
open Equator.Rigid (normalizedLaw)
open Translation (Tilt)
open Joining.Experiment (Pixels)
open Joining.Experiment.Reading (InnerLimit)
open Frontier.Letter.Physical (frames shadows)
open Frontier.Letter.Physical.TreeLaw (Rules charts chartPrice topRule areas samples privateRows)
open Frontier.Letter.Physical.Window (region bridge chosen)
open scoped Topology

variable {T₀ : Tilt (Word B m)} {δ' D₀ t' : ℝ} {j N a : ℕ}
    {Q : FieldLaw 2} {U₀ : Reference.Sensor (Field 2) B}
    {g : Menu ξ m s.length η χ c}

theorem not_upper {T : Type} {M : Frontier.Layout T}
    {I : Finset T} {ε : ℝ} (hr : Frontier.Letter.Physical.Cut.Request M a c ε I δ)
    (hh : ∀ i, M.pivot ≤ M.level i) (d : ℕ) :
    ¬ (∀ i ∈ I, M.level i + d < M.pivot) := by
  intro h
  cases hr with
  | batch _ _ _ hm hp _ =>
    have he : I.Nonempty := card_pos.mp (by have := card_pos.mpr hp; omega)
    obtain ⟨i,hi⟩ := he
    exact (not_lt.mpr ((hh i).trans (Nat.le_add_right ..))) (h i hi)
  | @single i hu _ => exact (not_lt.mpr (hh i)) hu

def lower (g : Menu ξ m s.length η χ c) (H : Word B m → Law B)
    (h : T₀.Disk δ' D₀) (ht : |t'| < δ') (R N : ℕ)
    (U₀ : Reference.Sensor (Field 2) B) (Q : FieldLaw 2)
    (k j a v : ℕ) (o : Shield.Lattice.Space) (Λ : Finset Site) : Prop :=
  let L₀ := charts T₀ R N
  let L₁ := (region L₀ Λ).grow (k+1)
  ∀ {ℓ : ℕ} {σ : Sensor L₁} (y : Scene L₁ ℓ (k+1) v g.R o σ)
    (mask : Issue L₁ s.length → Prop) (hz : ∀ z ∈ T₀.zone ∪ box R, (k+1,z) ∈ L₁.nodes)
    (hi : j < k) {I δ},
    Frontier.Letter.Physical.Cut.Request (Zoom.ledger y g.step mask k g.d) a c g.error I δ →
    ∀ ha : (I : Set _).Pairwise (Zoom.ledger y g.step mask k g.d).apart,
      let F := (frames (room g y mask) (epoch g y mask)).slice I ha
      let A := chosen (bridge L₀ Λ hi) F.bottom
      Frontier.Letter.Physical.TreeLaw.Lower (L := L₀.grow (j+1)) U₀ (normalizedLaw Q) H
        (chartPrice h ht R N) (k := j) (fun z h => (L₀.priced j z).mpr h)
        (F.removed (shadows hz)) A (δ/8) χ

omit [MeasurableSingletonClass B] [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem tests (g : Menu ξ m s.length η χ c) (H : Word B m → Law B) (K : Rules B m)
    (h : T₀.Disk δ' D₀) (ht : |t'| < δ') {Λ : Finset Site}
    (hl : lower (s := s) g H h ht R N U₀ Q k j a v o Λ) :
    let L₀ := charts T₀ R N
    let L₁ := (region L₀ Λ).grow (k+1)
    ∀ {ℓ : ℕ} {σ : Sensor L₁} (y : Scene L₁ ℓ (k+1) v g.R o σ)
      (mask : Issue L₁ s.length → Prop) (hz : ∀ z ∈ T₀.zone ∪ box R, (k+1,z) ∈ L₁.nodes)
      (hi : j < k),
      Frontier.Letter.Physical.TreeLaw.Tests (s := s) (L := L₀) (Λ := Λ)
        (room g y mask) (epoch g y mask) hz a c g.error χ (chartPrice h ht R N)
        (fun _ hx => hx) U₀ (normalizedLaw Q) H (entries T₀.base L₀.leaf)
        (fun z => topRule H K z.val) hi := by
  intro L₀ L₁ ℓ σ y mask hz hi I δ hr ha
  refine ⟨fun hh => (not_upper hr ?_ g.d hh).elim,fun _ => hl y mask hz hi hr ha⟩
  intro i
  change k+1-k ≤ (folder g.step y.positive y.raised mask).level i
  rw [Nat.add_sub_cancel_left]
  exact y.positive_level g.step mask i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
