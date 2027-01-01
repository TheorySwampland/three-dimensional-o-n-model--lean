module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Signs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Rows

/-! The physical stationary chart supplies the ordinary child identity, its exact normalization and the narrower layout. -/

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

omit [Nonempty A] in
theorem active_grid (S : Report.Step F u Δ σ m A Θ) :
    Cells m 1 (Full.position m S.r) (layout S) := by
  constructor
  · intro i
    rw [pitch,pow_one]
    rfl
  intro i
  rw [pitch,pow_one]
  exact Report.tile_zero

include C hb h₁ ha in
theorem active_chart : Stable S.η S.protect h.upper W₁ Q₀ K S.r := by
  have hq := (ha.margin.inner.trans ha.margin.outer).le
  let A₀ := Full.smaller hq (Full.Step.grid S H)
  have he : Cells m 1 (Full.position m S.r) A₀ :=
    ⟨(active_grid S).center,(active_grid S).scale⟩
  have ht := Local.Level.rows C.realizes C.compatible
  exact ⟨⟨A₀,he,C.branch_row H hb hq h₁ A₀ rfl rfl⟩,
    S.grading.lattice,ha.margin.positive,ht.total,C.branch_sum H hb hq⟩

include C hb in
omit [Nonempty A] in
theorem active_derivative (D₀ : Values n (A → Mass F u)) (c : A) :
    letter (Full.derivative S K hn ψ (U ∘ y) D₀) c =
      variation S.η S.protect S.region.small W₂ (layout S) (probability K) D₀ c := by
  rw [Full.derivative_letter S K hn ψ (C.branch_analytic hb)]
  simp only [variation,Local.Probe.vary_apply,Full.productMap]

include C hb h₁ in
theorem active_return (he : Samples W₁ D G h p t a (width m) P₀ X)
    (ht : ∀ᶠ d in atTop, Prepared F q m p t a D d) :
    Small (letterKernel P₀) (fun d =>
      harvest K S.r v h W₁ G u (d+1) -
        Full.derivative S K hn ψ (U ∘ y) (harvest K S.r v h W₁ G u d) -
        ha.margin.forcing S.η S.protect h.upper X W₁ (layout S) hp (probability K)) := by
  have hq := (ha.margin.inner.trans ha.margin.outer).le
  exact harvest_return (r := h) (Z := W₂) (C.chartAt S.region.small) (C.chartAt h.upper)
    C.invariant (active_chart H C hb h₁ h ha) ha.margin (active_grid S) hp
    (fun j c => (congrFun (C.branch_widen H hb hq j) c).symm) S.region.small
    (active_derivative C hb) ha he ht


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
