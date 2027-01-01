module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Bridge.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Bridge.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Width


/-! The stationary response theorem for the exact trial letters. No assumption on the response of the initial magnetic columns remains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Bridge

open Network Network.Flow Finset Filter
open Flow.Slot (Mass Room)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Report (Step)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Restart.Symmetry (Group3 Signed bits)
open scoped Classical Topology

variable {κ A : Type} [Fintype A] [Nonempty A]
    {F : Network.Flow.Frame κ} {q v u s b γ : ℝ} {η : Wide} {n : ℕ}
    {a : Critical.Spacing} {H : Family → Jet ℂ (n+1)}
    {D : Word.Data n} {P : Family → Jet ℂ n} {Q : Probes n F u}

    {ρ : Group3 →* Equiv.Perm A} {Θ : Type} [Fintype Θ] {m : ℕ} {Δ σ b' : ℝ}
    {S : Step F u Δ σ m (A × Tag.Bits) Θ} {K : Reference.Channel (width m) (A × Tag.Bits)}

open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary (Stable)
open Full.Step (Control initial_normalized)
open Pattern (graph)

set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 1800

local notation "Λ" => (A × Tag.Bits)
local notation "π₀" => Magnetic.Initial.Orbit.project (F := F) (u := u) (bits ρ)
local notation "E" => Λ → Mass F u

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {Z : ι → MvPowerSeries ι ℝ} {M M' : ℕ}
    {hn : n ≤ M} {hn' : n+1 ≤ M'}
    {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {ψ' : QuotientRing ι Z M' →ₐ[ℝ] RealJet (n+1)}
    {o : F.Tables} {y : (ι → ℝ) → Table.Map F.Tone}
    {U : Table.Map F.Tone → (A × Tag.Bits → Mass F u)} {Y : (A × Tag.Bits → Mass F u)}
    (C : Full.Step.Control S K (bits ρ) hn ψ o y) (C' : Full.Step.Control S K (bits ρ) hn' ψ' o y)
    (G : Report.Region S.grading u q S.r b') (hb : 1 < b')
    (hu : S.Branch (Magnetic.Initial.Orbit.project (bits ρ)) Y U)
    (hz : ∀ i, constantCoeff (Z i) = 0)
    (h : Seed.Aperture F q v u s b a) (V : Values n (Mass F q))
    (h₁ : ∀ i, s ≤ ((Full.layout S).scale i).val) (hs₀ : s ≤ 1)
    (w : Letter.Pattern (A × Tag.Bits)) (L : Module.Dual ℝ (Jet ℂ n))
    (hN : Room F q S.η (F.ratio.val^3)) (bN : Flow.Slot.Placement F q)
    (hW : Room F u S.η (F.ratio.val^3)) (bW : Flow.Slot.Placement F u)
    (T : Link.Sheet hn ψ hW o y)
    (c : ℝ) (hs : Stable S (Magnetic.Initial.Orbit.project (bits ρ)) Y (Start.initial hW bW c Δ) U)

local notation "hq" => h.margin.inner.trans (h.margin.outer.trans S.region.small)
local notation "hqu" => le_of_lt (h.margin.inner.trans h.margin.outer)
local notation "P₀" => exteriorRead hn ψ S.protect hq S.η o y
local notation "P₂" => exteriorRead hn' ψ' S.protect S.region.small S.η o y
local notation "R" => Full.printed ψ S.η o y
local notation "R'" => Full.printed ψ' S.η o y
local notation "C₀" => C.measured G hu hs hz h.margin V h₁ hs₀ w L
local notation "z₄" => graph S.η S.protect S.region.small h.margin.positive_outer w (expand hn' ψ' (U ∘ y))
local notation "b₀" => L (Jet.dot n (pair (P₂ Placement.empty) z₄))

variable {d : Jet ℂ n}
    (hr : Word.Rule F (Full.printed ψ S.η o y) (Full.printed ψ' S.η o y) D) (hd : Word.Charged F (Full.printed ψ S.η o y) D d) (hS : Color.SignedCost F (Full.printed ψ S.η o y) D)
    (hV : Word.Recognizes (exteriorRead hn ψ S.protect (h.margin.inner.trans (h.margin.outer.trans S.region.small)) S.η o y) D V)
    (hf : ∀ g, Color.act g V = V) (hR : Link.Resolves (exteriorRead hn ψ S.protect (h.margin.inner.trans (h.margin.outer.trans S.region.small)) S.η o y) S.η S.protect (h.margin.inner.trans (h.margin.outer.trans S.region.small)) V)
    {l : ℕ} (hrat : F.ratio.val = (l:ℝ)) (hl : Odd l) (hl₀ : 1 < l)
    {x : ℕ → Values n (A × Tag.Bits → Mass F u)} {c₀ : ℝ}
    (hFine : Fine (C.measured G hu hs hz h.margin V h₁ hs₀ w L) x c₀)

include hN bN T hr hd hS hV hf hR hrat hl hl₀ hFine C' hb in

theorem letters : Response C₀ (Limit.response C₀) b₀ := by
  obtain ⟨D₀,hi⟩ := supply ρ h hN bN hW T c Δ hr hd hS hV hf rfl
  have hγ : 1 < F.ratio.val^3 :=
    one_lt_pow₀ (one_lt_pow₀ F.period_gt F.long_pos) (by decide)
  exact response C C' G hb hu hs hz h V h₁ hs₀ w L
    (initial_normalized hN bN ρ c Δ) (initial_normalized hW bW ρ c Δ)
    (Level.widen_start hqu hN bN hW bW c Δ) hr hV hf hR hi hW T hγ hrat hl hl₀ hFine

include bN T hrat hl hl₀ hFine C' hb in
theorem inserted (hp : Profile hn ψ ψ' hN o y V D d) :
    Response C₀ (Limit.response C₀) b₀ :=
  letters C C' G hb hu hz h V h₁ hs₀ w L hN bN hW bW T c hs
    hp.rule hp.charged hp.signed hp.recognizes hp.fixed hp.resolves hrat hl hl₀ hFine

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Bridge
end
