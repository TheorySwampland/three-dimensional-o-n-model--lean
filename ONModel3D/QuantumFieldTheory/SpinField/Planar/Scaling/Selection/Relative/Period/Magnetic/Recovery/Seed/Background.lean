module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Active

/-! Project the physical insertion to the signed zero-sum subspace and recover the prescribed background with a summable remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Network Network.Flow Finset
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Slot (Mass Room)
open Placement (Layout)
open Recovery.Local (letter multiply)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MvPowerSeries Filter
open scoped Classical Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry
  (Group3 Signed)
open Full (layout probability derivative)
open Full.Step (Control localJet grid)
open Critical (Spacing)
open Magnetic.Germ (specialize formal)

variable {κ ι A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {u q b γ Δ σ : ℝ} {n m : ℕ}
    {S : Report.Step F u Δ σ m A Θ} (H : Report.Region S.grading u q S.r b)
    [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ} {M : ℕ}
    {K : Reference.Channel (width m) A} {ρ : Group3 →* Equiv.Perm A}
    {hn : n ≤ M} {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {y : (ι → ℝ) → Table.Map F.Tone}
    {U : Table.Map F.Tone → A → Mass F u} {Y V : A → Mass F u}
    (C : Full.Step.Control S K ρ hn ψ o y) (hb : S.Branch (Initial.Orbit.project ρ) Y U)

variable [Nonempty A] {v s : ℝ} {a : Spacing} (h₁ : 1 < b)
    (h : Room F q S.η γ) (ha : Aperture F q v u s (width m) a)
    (hp : ∀ i, s ≤ ((layout S).scale i).val) (hs₀ : s ≤ 1)
    {p t : ℕ} {D : Finset Site} {G : (↥D → A) → Jet ℂ n}
    {X : Values n (Mass F q)}

local notation "P₀" => exteriorRead hn ψ S.protect S.region.small S.η o y
local notation "Q₀" => exteriorRead hn ψ S.protect h.upper S.η o y
local notation "W₁" => localJet S H ρ hn ψ y (U ∘ y)
local notation "W₂" => expand hn ψ (U ∘ y)
local notation "χ" => Local.openTest hn ψ S.protect S.region.small S.η o y
local notation "obs" => Cylinder.observation S.protect ha.margin.positive_outer S.region.small S.η o U
local notation "read₀" => fun c => specialize ψ (formal (obs c ∘ y))

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

include C hb h₁ in
theorem active_total (he : Samples W₁ D G h p t a (width m) P₀ X)
    (ht : ∀ᶠ d in atTop, Prepared F q m p t a D d)
    (hg : ∀ (g : Signed (Fin 2)) z, G ((ρ (1,g)).symm ∘ z) = G z) :
    Small (letterKernel P₀) (fun d =>
      harvest K S.r v h W₁ G u d - Full.Center.projection ρ (harvest K S.r v h W₁ G u d) -
        Full.Center.background (ha.margin.total S.η S.protect h.upper X)) := by
  have hs := (Local.Level.rows C.realizes C.compatible).signed
  have hv (d : ℕ) :
      Full.Center.average ρ (harvest K S.r v h W₁ G u d) = harvest K S.r v h W₁ G u d :=
    signed_harvest (C.local_project H hb) hs hg d
  refine Full.Center.small ρ ?_ ?_
  · refine ⟨fun _ => 0,by simp,fun d => ?_⟩
    simp only [hv,sub_self,Submodule.zero_mem]
  simp only [Full.Center.sum_apply]
  exact harvest_total (r := h) (C.chartAt S.region.small) (C.chartAt h.upper) C.invariant
    (active_chart H C hb h₁ h ha) ha he ht


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
