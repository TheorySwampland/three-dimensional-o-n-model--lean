module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Tests
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Ledger

/-! Scope the limiting test to ledgers remembering the actual crossing
walk. This leaves all probabilities and all finite prices unchanged. -/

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

variable (g : Menu ν m n δ χ c)

abbrev trailRoom (y : Scene L ℓ N v g.R o σ) (k : ℕ) (mask : Issue L n → Prop) :=
  y.room g.d (Zoom.ledger_order y g.step mask k g.d) g.ample

theorem trailEpoch (y : Scene L ℓ N v g.R o σ) (k : ℕ) (mask : Issue L n → Prop) :
    Epoch L (y.dossier g.d mask) (Zoom.ledger y g.step mask k g.d) N k g.d :=
  (Zoom.ledger_order y g.step mask k g.d).epoch_at rfl rfl g.jump.positive

def Screened (g : Menu ν m s.length δ χ c)
    (L : Layout m) (rows : Rows L B)
    (τ : Balance.Track B ρ J b₀ G) (price : PricesAt B m Z)
    (hν : IsFreeBoundaryState betaChi ν) (k i₀ v : ℕ) (z : Site) :=
  ∀ {ℓ : ℕ} {σ : Sensor L}
    (y : Scene L ℓ (k+1+i₀+1) v g.R (axis 1 z) σ)
    (mask : Issue L s.length → Prop)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes),
    Tables (s := s) hν τ rows price (g.trailRoom y k mask)
      (g.trailEpoch y k mask) hz c g.error χ

variable {g : Menu ν m s.length δ χ c}

theorem Screened.fund (hh : g.Screened (s := s) L rows τ price hν k i₀ v z)
    (ha : Source.Funding ρ rows price k g.d g.R g.error)
    (f : Source rows y₀ (k+1+i₀) v g.R (axis 1 z) σ)
    (mask : Issue L s.length → Prop)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) :
    Source.Fund (s := s) f hν τ price mask (Zoom.ledger f.scene g.step mask k g.d)
      g.d g.r₀ c g.error χ :=
  ⟨ha,g.cost.le,g.leakage.1.le,g.jump.positive,g.ample,Zoom.ledger_order f.scene g.step mask k g.d,
    rfl,rfl,hz,hh f.scene mask hz⟩

open Frontier.Letter.Physical.TreeLaw (Rules)
open Frontier.Letter.Physical.TreeLaw (charts chartPrice topRule)
open Frontier.Letter.Physical.Window (region)
open Critical
open Equator.Rigid (normalizedLaw)
open Translation (Tilt)
open Experiment (Pixels)
open Experiment.Reading (InnerLimit regroup)
open Filter
open scoped Topology

variable {T₀ : Tilt (Word B m)} {δ' D₀ t' : ℝ}
    {Q : FieldLaw 2} {U₀ : Reference.Sensor (Field 2) B}
    {g : Menu ν m s.length δ χ c}

def checks (g : Menu ν m s.length δ χ c) (H : Word B m → Law B) (K : Rules B m)
    (h : T₀.Disk δ' D₀) (ht : |t'| < δ') (R N : ℕ)
    (U₀ : Reference.Sensor (Field 2) B) (Q : FieldLaw 2)
    (k j a v i : ℕ) (z : Site) (Λ : Finset Site) : Prop :=
  let L₀ := charts T₀ R N
  let L₁ := (region L₀ Λ).grow (k+1)
  ∀ {ℓ : ℕ} {σ : Sensor L₁}
    (y : Scene L₁ ℓ (k+1+i+1) v g.R (axis 1 z) σ)
    (mask : Issue L₁ s.length → Prop)
    (hz : ∀ z ∈ T₀.zone ∪ box R, (k+1,z) ∈ L₁.nodes) (hi : j < k),
    Frontier.Letter.Physical.TreeLaw.Tests (s := s) (L := L₀) (Λ := Λ)
      (g.trailRoom y k mask) (g.trailEpoch y k mask) hz a c g.error χ
      (chartPrice h ht R N) (fun _ hx => hx) U₀ (normalizedLaw Q)
      H (entries T₀.base L₀.leaf) (fun z => topRule H K z.val) hi

end Menu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
