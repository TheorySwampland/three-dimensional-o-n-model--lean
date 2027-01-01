module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Join

/-! At every occupied or unoccupied site the insertion and the prescribed gap read have the same limit as the balanced lattice sum. -/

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
theorem active_limit (he : Samples W₁ D G h p t a (width m) P₀ X)
    (ht : ∀ᶠ d in atTop, Prepared F q m p t a D d)
    (hf : Flight K S.r G (read₀)) (w : Letter.Pattern A)
    (L : Module.Dual ℝ (Jet ℂ n)) (i : Site) {c : ℝ}
    (hc : Tendsto (fun d => L (digits K (read₀) G w i d)) atTop (𝓝 c)) :
    Tendsto (fun d =>
      Local.insertion S.η S.protect S.region.small ha.margin.positive_outer W₂ w χ L i
        (harvest K S.r v h W₁ G u d) +
        ha.margin.gapRead S.region.small hs₀ S.η S.protect X W₁ w χ L i) atTop (𝓝 c) := by
  have hq := (ha.margin.inner.trans ha.margin.outer).le
  have hl : GridReads S.η S.protect h.upper W₁ P₀ (read₀) :=
    C.grid_law H hb ha.margin.positive_outer hq
  refine combine_limit (r := h) (Z := W₂) (C.chartAt S.region.small) (C.chartAt h.upper)
    C.invariant (active_chart H C hb h₁ h ha) S.region.small hs₀ hl hf w i χ
    (Full.read_empty S.protect S.region.small S.η o hn ψ C.analytic)
    L ha (fun j c => (congrFun (C.branch_widen H hb hq j) c).symm) ht hc ?_
  exact strip_limit ha S.region.small hs₀ w i hn ψ o C.analytic he L


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
