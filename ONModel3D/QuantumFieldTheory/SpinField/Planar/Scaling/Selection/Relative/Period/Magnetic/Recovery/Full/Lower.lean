module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Restriction

/-! The lower-order induction hypothesis supplies both the canonical and arbitrary placement readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step

open Network Network.Flow Finset
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Slot (Mass Room)
open Initial.Place (Invariant)
open Report (Step Active Mode)
open Placement (Layout)
open Recovery.Local (letter multiply)
open Initial.Step (stage level mask)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MvPowerSeries Filter
open scoped Classical Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry (Group3 Signed bits)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Letter.Packet.Field.Symmetry (Compatible)

variable {κ ι A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {u v b γ Δ σ : ℝ} {n m : ℕ} {η : Wide}
    {P : Probes n F u} {Q : Probes n F v} {R : Family → Jet ℂ n}
    (S : Report.Step F u Δ σ m A Θ) (H : Report.Region S.grading u v S.r b)
local notation "E" => (A → Mass F u)


open UniqueCFT.Rigidity.Arc (realForm)
open Seed (OnGrid)

variable {S}
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r M : ℕ} {K : Reference.Channel (width m) A} {e : Module.Basis (Fin r) ℝ V}
    {p : Letter.Pattern A → MvPowerSeries (Fin r) ℝ} {q : Reference.Letters A}
    {Z : Fin r → MvPowerSeries (Fin r) ℝ}
    {a : StationaryCoordinates K e p q Z} {ρ : Group3 →* Equiv.Perm A}
    {hn : n ≤ M} {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {y : (Fin r → ℝ) → Table.Map F.Tone}
    {Y : A → Mass F u} {B : Table.Map F.Tone → A → Mass F u}

local notation "Q₀" => exteriorRead hn ψ S.protect S.region.small S.η o y
local notation "W" => localJet S H ρ hn ψ y (B ∘ y)

namespace Control

variable (C : Control S K ρ hn ψ o y)
    (hb : S.Branch (Initial.Orbit.project ρ) Y B)
    (hp : 0 < u)
    (ha : Agreement a (Cylinder.observation S.protect hp S.region.small S.η o B) y ψ)
include C hb ha

theorem lower_grid (h : v ≤ u) (X : Finset Site) (d : ℝ) (hd : 0 < d)
    (T : Layout F v u X.card) (hg : OnGrid X T d) (z : ↥X → A) :
    pair (Q₀ Placement.empty) (multiply n (T.product S.η S.protect (h.trans_lt S.region.small))
      (fun i => letter W (z (X.equivFin.symm i)))) = (fun w => ((realForm n).val.comp ψ) (a.eval M (p w))) ⟨X,z⟩ :=
  (C.grid_law H hb hp h X d hd T hg z).trans (ha.law _).symm

theorem lower_reads (h : v ≤ u) (r₀ : Room F v S.η γ) :
    Seed.Localized.Reads hn ψ (o := o) (y := y) r₀ W (fun w => ((realForm n).val.comp ψ) (a.eval M (p w))) := by
  have hv : 0 < v := by linarith only [r₀.lower]
  exact ⟨hv,fun w => (C.narrow_law H hb hp h hv w).trans (ha.law w).symm⟩

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
