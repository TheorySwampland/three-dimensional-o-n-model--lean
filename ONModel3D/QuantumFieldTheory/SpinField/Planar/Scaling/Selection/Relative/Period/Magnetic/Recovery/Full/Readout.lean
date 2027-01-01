module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Probe

/-! The common cylinder law on the wide and narrow representatives of the same branch. -/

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

variable [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ} {M : ℕ}
    (K : Reference.Channel (width m) A) (ρ : Group3 →* Equiv.Perm A)
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    (o : F.Tables) (y : (ι → ℝ) → Table.Map F.Tone)

open Magnetic.Germ (specialize)
open Seed (OnGrid)
variable {S K ρ hn ψ o y}
    {Y : A → Mass F u} {B : Table.Map F.Tone → A → Mass F u}

local notation "Q₀" => exteriorRead hn ψ S.protect S.region.small S.η o y
local notation "W" => localJet S H ρ hn ψ y (B ∘ y)

namespace Control

variable (C : Control S K ρ hn ψ o y)
    (hb : S.Branch (Initial.Orbit.project ρ) Y B)
    (hp : 0 < u)
local notation "obs" => Cylinder.observation S.protect hp S.region.small S.η o B
include C hb

theorem chamber_read (w : Letter.Pattern A) :
    pair (Q₀ Placement.empty) (multiply n
      (((Local.chamber F hp w.1 0).layout S.region.small).product S.η S.protect S.region.small)
      (fun i => letter (expand hn ψ (B ∘ y)) (Local.Probe.labels w i))) =
      specialize ψ (Magnetic.Germ.formal (obs w ∘ y)) := by
  let T := Local.chamber F hp w.1 0
  refine (grid_read (C.chartAt S.region.small) C.invariant S.protect S.region.small hp
    w.1 T.zoom.property (T.layout S.region.small) (Cylinder.layout F w.1 hp S.region.small)
    ⟨fun _ => rfl, fun _ => rfl⟩ ⟨fun _ => rfl, fun _ => rfl⟩ _).trans ?_
  exact cylinder_read S.protect hn ψ S.region.small o C.analytic hp (C.branch_analytic hb) w.1 w.2

theorem grid_law (h : v ≤ u) (X : Finset Site) (d : ℝ) (hd : 0 < d)
    (T : Layout F v u X.card) (hg : OnGrid X T d) (z : ↥X → A) :
    pair (Q₀ Placement.empty) (multiply n (T.product S.η S.protect (h.trans_lt S.region.small))
      (fun i => letter W (z (X.equivFin.symm i)))) =
      specialize ψ (Magnetic.Germ.formal (obs ⟨X,z⟩ ∘ y)) := by
  let L := Cylinder.layout F X hp S.region.small
  rw [grid_read (C.chartAt S.region.small) C.invariant S.protect (h.trans_lt S.region.small)
    hp X hd T (smaller h L) hg ⟨fun _ => rfl,fun _ => rfl⟩,
    ← widen_jet h S.η S.protect S.region.small L (smaller h L) rfl rfl]
  have he (a : A) (i : Index n) :
      widen h S.η (letter W a i) = letter (expand hn ψ (B ∘ y)) a i :=
    congrFun (C.branch_widen H hb h i) a
  simp_rw [he]
  exact cylinder_read S.protect hn ψ S.region.small o C.analytic hp (C.branch_analytic hb) X z

theorem narrow_law (h : v ≤ u) (hv : 0 < v) (w : Letter.Pattern A) :
    Local.read (multiply n
      ((Cylinder.layout F w.1 hv (h.trans_lt S.region.small)).product S.η S.protect
        (h.trans_lt S.region.small))
      (fun i => letter W (w.2 (w.1.equivFin.symm i))))
      (Local.openTest hn ψ S.protect (h.trans_lt S.region.small) S.η o y) =
      specialize ψ (Magnetic.Germ.formal (obs w ∘ y)) := by
  rw [← outside_read S.protect (h.trans_lt S.region.small) hn ψ S.region.small o C.analytic h]
  exact C.grid_law H hb hp h w.1 _ (Cylinder.unit F w.1 hv).property _
    ⟨fun _ => rfl,fun _ => rfl⟩ w.2

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
