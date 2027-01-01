module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Aperture

/-! The child cells and the initial projected alphabet use the same positive aperture. -/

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

open Critical (Spacing)

theorem grid_bound (i : Child m S.r) :
    (width m : ℝ)⁻¹ ≤ ((layout S).scale i).val :=
  (Report.tile_zero (F := F) (m := m)).symm.le

include S in
theorem choose_aperture (hpu : 0 < v) (hvu : v < u) (hm : 1 < (width m:ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ w, ∃ a : Spacing, a.val < δ ∧ Seed.Aperture F v w u (width m:ℝ)⁻¹ (width m:ℝ) a := by
  obtain ⟨w,h₁,h₂⟩ := exists_between hvu
  exact ⟨w,Seed.exists_aperture hpu h₁ h₂ S.region.small
    (inv_pos.mpr (Report.mesh_pos _)) hm S.grading.lattice hδ⟩

variable {S K ρ hn ψ o y}
    {Y : A → Mass F u} {B : Table.Map F.Tone → A → Mass F u}

namespace Control

variable (C : Control S K ρ hn ψ o y)
    (hb : S.Branch (Initial.Orbit.project ρ) Y B)
include C hb

theorem local_project (i : Index n) :
    Initial.Orbit.project ρ (localJet S H ρ hn ψ y (B ∘ y) i) =
      localJet S H ρ hn ψ y (B ∘ y) i := by
  have ha := C.inside_analytic H _ (C.branch_analytic hb)
  have he := average_eq ρ hn ψ ha (.of_forall fun _ => Initial.Orbit.idempotent _ _)
  exact congrFun he i

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
