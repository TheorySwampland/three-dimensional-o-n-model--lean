module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Bridge.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Pattern.Measure


/-! Use the physical ordinary identity on every finite iterate while reading its full response on the contracted trajectory. -/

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
    {S : Step F u Δ σ m A Θ} {K : Reference.Channel (width m) A}

open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary (Stable)
open Full.Step (Control depthJet compressed localJet normalized)
open Iterate (along run)
open Level (track raw ordinary)
open Pattern (graph)

set_option maxHeartbeats 1900000
set_option maxRecDepth 4000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {Z : ι → MvPowerSeries ι ℝ} {M M' : ℕ}
    {hn : n ≤ M} {hn' : n+1 ≤ M'}
    {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {ψ' : QuotientRing ι Z M' →ₐ[ℝ] RealJet (n+1)}
    {o : F.Tables} {y : (ι → ℝ) → Table.Map F.Tone}
    {U : Table.Map F.Tone → A → Mass F u} {Y B : A → Mass F u}
    (C : Full.Step.Control S K ρ hn ψ o y) (C' : Full.Step.Control S K ρ hn' ψ' o y)
    (G : Report.Region S.grading u q S.r b') (hb : 1 < b')
    (hu : S.Branch (Magnetic.Initial.Orbit.project ρ) Y U)
    (hs : Stable S (Magnetic.Initial.Orbit.project ρ) Y B U)
    (hz : ∀ i, constantCoeff (Z i) = 0)
    (h : Seed.Aperture F q v u s b a) (V : Values n (Mass F q))
    (h₁ : ∀ i, s ≤ ((Full.layout S).scale i).val) (hs₀ : s ≤ 1)
    (w : Letter.Pattern A) (L : Module.Dual ℝ (Jet ℂ n))

local notation "hq" => h.margin.inner.trans (h.margin.outer.trans S.region.small)
local notation "hqu" => le_of_lt (h.margin.inner.trans h.margin.outer)
local notation "P₀" => exteriorRead hn ψ S.protect hq S.η o y
local notation "P₁" => exteriorRead hn ψ S.protect S.region.small S.η o y
local notation "P₂" => exteriorRead hn' ψ' S.protect S.region.small S.η o y
local notation "R" => Full.printed ψ S.η o y
local notation "R'" => Full.printed ψ' S.η o y
local notation "Ω" => openTest hn ψ S.protect S.region.small S.η o y
local notation "F₀" => run (along (S.action (Magnetic.Initial.Orbit.project ρ)) y) B
local notation "T₀" => h.margin.total S.η S.protect hq V
local notation "C₀" => C.measured G hu hs hz h.margin V h₁ hs₀ w L
local notation "G₀" => (fun j => Full.derivative S K hn ψ (F₀ j))
local notation "G₁" => (fun j => compressed S ρ hn ψ y (F₀ j))

variable {X : A → Mass F q} {D₀ : Values n (A → Mass F u)}
    (hX : normalized ρ S.η X) (hB : normalized ρ S.η B)
    (hw : widen (le_of_lt (h.margin.inner.trans h.margin.outer)) S.η ∘ X = B)
    (hr : Word.Rule F (Full.printed ψ S.η o y) (Full.printed ψ' S.η o y) D) (hV : Word.Recognizes (exteriorRead hn ψ S.protect (h.margin.inner.trans (h.margin.outer.trans S.region.small)) S.η o y) D V)
    (hf : ∀ g, Color.act g V = V) (hR : Link.Resolves (exteriorRead hn ψ S.protect (h.margin.inner.trans (h.margin.outer.trans S.region.small)) S.η o y) S.η S.protect (h.margin.inner.trans (h.margin.outer.trans S.region.small)) V)
    (hi : Initial ρ v (Full.printed ψ S.η o y) (exteriorRead hn ψ S.protect S.region.small S.η o y) D S.η X (h.margin.total S.η S.protect (h.margin.inner.trans (h.margin.outer.trans S.region.small)) V) D₀)

local notation "N₀" => track S K hqu G X
local notation "D₁" => ordinary S K hqu G h.margin hq h₁ V X D₀
local notation "W₀" => depthJet S G ρ hn ψ y B X
local notation "W₁" => (fun j => expand hn ψ (F₀ j))
local notation "W₂" => (fun j => expand hn' ψ' (F₀ j))
local notation "A₀" => (fun j => h.margin.forcing S.η S.protect hq V (W₀ j)
  (Full.layout S) h₁ (Full.probability K))
local notation "E₀" => Limit.orbit C₀ G₀ G₁ A₀ D₀

local notation "p₁" => (fun j => insertion S.η S.protect S.region.small h.margin.positive_outer (W₁ j) w Ω L)
local notation "g₁" => (fun j => h.margin.gapRead S.region.small hs₀ S.η S.protect V (W₀ j) w Ω L)
local notation "z₁" => (fun j => graph S.η S.protect S.region.small h.margin.positive_outer w (W₁ j))
local notation "z₂" => (fun j => graph S.η S.protect S.region.small h.margin.positive_outer w (W₂ j))
local notation "b₁" => (fun j => L (Jet.dot n (pair (P₂ Placement.empty) (z₂ j))))

include hr hV hi C in
omit [Nonempty A] in
theorem at_letter (j : ℕ) (i : Fin w.1.card) :
    Pattern.tuple w (N₀ j) (D₁ j) i ∈ Echo.space v R P₁ D S.η := by
  have p := Full.chart hn ψ S.protect hq S.η o C.analytic
  have p' := Full.chart hn ψ S.protect S.region.small S.η o C.analytic
  exact Level.paired S K hqu G h.margin hq h₁ V X D₀ p p' hr
    (h.core (Full.layout S) h₁) hV hi.paired j (Probe.labels w i)

include hr hV hi C hB hb hw

include hX hf hR C' in
theorem actual (j : ℕ) :
    HasSum (fun i => p₁ j i (E₀ j) + g₁ j i) (b₁ j) := by
  have he := shadow C G hb hu hs hz h V h₁ hs₀ w L hX hB hw hf hR hi j
  exact Pattern.measured S.protect S.region.small h hs₀ w L V (C'.chartAt S.region.small)
    (N₀ j) (D₁ j) (W₁ j) (W₀ j) (E₀ j) (W₂ j) C.analytic hr hV
    (depth_eq C G hb h hB hw j) (width_eq C G h hB hw j) he.1
    (high_eq C' G h hB hw j) (at_letter C G h V h₁ w hr hV hi j)

variable {l d : ℕ} (hh : Room F u S.η γ)
    (T : Far.Halo F u (chamber F h.margin.positive_outer w.1 0).zoom d)
    (hrat : F.ratio.val = (l:ℝ)) (hl : Odd l) (hl₀ : 1 < l) (hd : w.1 ⊆ box d)

include h₁ hrat hl hl₀ hd in
omit [Nonempty A] in
theorem annular (t j : ℕ) :
    Pattern.distant (η := S.η) S.protect S.region.small h w L V T P₁
      (Link.Sheet.layer hh 1 t (z₁ j)) =
      (∑ i ∈ box (Grid.level l d (t+1)), g₁ j i) - ∑ i ∈ box (Grid.level l d t), g₁ j i := by
  exact Pattern.increment S.protect S.region.small h hs₀ w L V (N₀ j) (D₁ j)
    (W₁ j) (W₀ j) C.analytic hr hV (depth_eq C G hb h hB hw j)
    (width_eq C G h hB hw j) (at_letter C G h V h₁ w hr hV hi j) hh T hrat hl hl₀ hd t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Bridge
end
