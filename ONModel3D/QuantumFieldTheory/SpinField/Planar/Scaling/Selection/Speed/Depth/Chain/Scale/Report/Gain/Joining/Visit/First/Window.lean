module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.First.Calibrated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.First.Attraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Driven

/-! A single attraction neighborhood serves every measured kernel and calibrated experiment near the base slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step

open Network Network.Flow Finset
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing complexSeries)
open Slot (Mass)
open Report (Step Active Mode)
open Recovery.Local (letter multiply)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MvPowerSeries Filter
open scoped Classical Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry (Group3)
open Magnetic.Germ (specialize formal)

variable {κ ι A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {u Δ σ : ℝ} {n m : ℕ}
    {S : Report.Step F u Δ σ m A Θ}
local notation "E" => (A → Mass F u)

variable [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ} {M : ℕ}
    {K : Reference.Channel (width m) A} {ρ : Group3 →* Equiv.Perm A}
    {hn : n ≤ M} {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {y : (ι → ℝ) → Table.Map F.Tone}
    {τ : Type} [Fintype τ] {g : τ → (ι → ℝ) → ℝ}

local notation "prj₀" => Initial.Orbit.project (F := F) (u := u) ρ
local notation "obs" => Cylinder.observation S.protect

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Reference (entries Letters Reader Tilt Translation line)
open Letter.Period.Magnetic.Cylinder (cylinder)

variable {hp : 0 < u} [MeasurableSpace A] [MeasurableSingletonClass A]
    {x : Table.Map F.Tone} {V W : A → Mass F u}

local notation "panel" => cylinder S.protect hp S.region.small S.η o x

variable {U : Reader A} {μ : FieldLaw 2} {p : Seminorm ℝ (SpinTest 2)} {L : SpinTest 2 → ℝ}

open Speed.Depth.Chain.Scale.Report.Gain.Joining
open Letter.Packet.Field.Symmetry (Covariant)
open Critical
variable {q d : ℝ} {G : Initial.Layout F u q} {J : Interaction.Kernel 2}

open Spherical.Pressure (Calibrated)
open Network.Flow.Slot (Gauge dimension)
open Calibration.Stationary (Attracts)
variable {Y : ℝ → A → Mass F u} {B : Table.Map F.Tone → A → Mass F u} {Q : FieldLaw 2} {C : ℝ}

theorem calibrated (hr : Meet.Restart.Regular U) (hc : Covariant ρ U)
    (hg : Gauge o S.η Δ) (hb : S.op.base = F.slice o S.η.width)
    (hY : AnalyticAt ℝ Y Δ) (hσ : 0 < σ) (hΔ : 0 < Δ)
    (hs : Δ + 4*σ < 3/2) (hl : Placement.loss F S.η.val ≤ σ)
    (hV : ∀ d, |d-Δ| ≤ σ → Initial.Moving.Certified G S.η d (Y d) U)
    (ha : Attracts S prj₀ (prj₀ (Y Δ)) B) (hp : 0 < u) (K : Reference.Channel (width m) A) :
    ∀ᶠ z in 𝓝 S.op.base, ∀ (J : Interaction.Kernel 2) (d : ℝ) (L : SpinTest 2 → ℝ),
    dimension o S.η z = d → Advances S K ρ hp o z →
    Precision.Probe.Ordinary S.η (F.put o S.η.width z) J d →
    Mobius.Table.Symmetric J → Interaction.Conformal J d →
    (∀ μ, Reference.Generates (line L) μ → RepresentsCompactMoments μ J ∧ Spherical.SignedLaw μ) →
    Calibrated Q p C L → Letter.Stationary.FiniteAt K U L
      (cylinder S.protect hp S.region.small S.η o z (B z)) := by
  filter_upwards [ha.moving hg hb hY hσ hΔ hs hl hV] with z h₀ J d L hd hv hx hsym hconf hm ht
  obtain ⟨hw,hV',hW⟩ := h₀ d hd
  obtain ⟨_,_,_,_,_,L',_⟩ := ht
  exact hv.driven L' hr hc hw hV' hx hsym hconf hm hW

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
