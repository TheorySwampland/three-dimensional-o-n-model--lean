module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Pattern.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Pattern.Equivalence


/-! Assemble the exact finite-depth pattern identity and shell increments in the actual moving letters. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2300000
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Pattern

open Network Network.Flow Finset Module
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes mem_nodes)
open Initial.Place (Valid act)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {w t : Family}

open Filter MeasureTheory
open UniqueCFT.Rigidity.Arc (Jet)
open Selection.Return.Local.Response
open Placement (Layout place stack)
open Flow.Slot (Mass point)
open Word (Data Rule Simple Recognizes)
attribute [local instance] jetGroup jetSpace jetComplete

variable {n k : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)}
    {D : Data n} {q u v s : ℝ} {η : Wide} {a : Spacing}
    {P₀ : Probes n F q} {P₁ : Probes n F u} (p : Full.Chart η P₀ P)
    (p' : Full.Chart η P₁ P) (r : Rule F P H D)
    (hA : 1 ≤ F.protect) (hu : u < 1/2)

open Echo (raised Atom)
open Chamber (site)
open Initial.Place (compose)
open Flow.Slot (scale)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Current.Multiple (norm_le_radius)

variable {A : Type} {I : Finset Site} {i : Site}
    (B₀ : Chamber F u I i) (hqu : q ≤ u)
    (x : Fin I.card → Flow.Slot.Local F q)
    (Y : Fin I.card → Values n (Mass F u))

variable {b : ℝ} (h : Seed.Aperture F q v u s b a) (hs : s ≤ 1)
    (w : Letter.Pattern A) (L : Dual ℝ (Jet ℂ n))
    (V : Values n (Mass F q)) (hV : Recognizes P₀ D V)
    {P₂ : Probes (n+1) F u} (p₂ : Full.Chart η P₂ H)

local notation "J" => Echo.Joint F q u n
local notation "G" => chamber F h.margin.positive_outer (Sigma.fst w) 0
local notation "h₁" => h.margin.inner.trans (h.margin.outer.trans hu)
local notation "h₂" => le_of_lt (h.margin.inner.trans h.margin.outer)

variable [Fintype A] (X : A → Mass F q) (D₀ : Values n (A → Mass F u))
    (W : Values n (A → Mass F u)) (U : Values n (A → Mass F q))
    (E : Values n (A → Mass F u)) (W' : Values (n+1) (A → Mass F u))


open MvPowerSeries
open UniqueCFT.Rigidity.Arc (QuotientRing RealJet)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {Z : ι → MvPowerSeries ι ℝ} {hn : n ≤ M} {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {y : (ι → ℝ) → Table.Map F.Tone} (hy : AnalyticAt ℝ y 0)

local notation "Q₀" => exteriorRead hn ψ hA h₁ η o y
local notation "Q₁" => exteriorRead hn ψ hA hu η o y
local notation "Ω" => openTest hn ψ hA hu η o y
local notation "χ" => Full.printed ψ η o y
local notation "ζ" => tuple w X D₀
local notation "X₁" => widen h₂ η ∘ X

variable (hr : Rule F (Full.printed ψ η o y) H D) (hV₀ : Recognizes (exteriorRead hn ψ hA (h.margin.inner.trans (h.margin.outer.trans hu)) η o y) D V)
    (hU : U - Power.pure 1 X ∈ letterKernel (exteriorRead hn ψ hA (h.margin.inner.trans (h.margin.outer.trans hu)) η o y))
    (hW : W - Power.pure 1 (widen (le_of_lt (h.margin.inner.trans h.margin.outer)) η ∘ X) ∈ letterKernel (exteriorRead hn ψ hA hu η o y))
    (hE : E - D₀ ∈ letterKernel (exteriorRead hn ψ hA hu η o y))
    (hW' : W' - Power.pure 1 (widen (le_of_lt (h.margin.inner.trans h.margin.outer)) η ∘ X) ∈ letterKernel P₂)

variable (hz : ∀ i, tuple w X D₀ i ∈ Echo.space v (Full.printed ψ η o y) (exteriorRead hn ψ hA hu η o y) D η)
include hr hy hW hV₀ hU hz

include p₂ hE hW' in
theorem measured :
    HasSum (fun i => insertion η hA hu h.margin.positive_outer W w Ω L i E +
        h.margin.gapRead hu hs η hA V U w Ω L i)
      (L (Jet.dot n (pair (P₂ Placement.empty)
        (graph η hA hu h.margin.positive_outer w W')))) := by
  have hc := Full.chart hn ψ hA hu η o hy
  have ht := target hr hA hu h w L p₂ X D₀ W' hW'
  have hg := finite (Full.chart hn ψ hA h₁ η o hy) hc hr hA hu h hs w L V hV₀ p₂ ζ hz
  have hd := marked_actual hA hu h w L X D₀ W E hy hr hW hE
  rw [ht]
  have he := hd.add hg
  rw [add_sub_cancel] at he
  exact he.congr_fun fun i => congrArg (_ + ·)
    (gap_actual hA hu h hs w L V X D₀ U hy hr hU i)

open Flow.Slot (Room)
open Link.Sheet (layer)
open Grid (level)

variable {γ : ℝ} {m l : ℕ} (hh : Room F u η γ)
    (C : Far.Halo F u (chamber F h.margin.positive_outer w.1 0).zoom m)
    (hrat : F.ratio.val = (l:ℝ)) (hl : Odd l) (hl₀ : 1 < l) (hw : w.1 ⊆ box m)

include hrat hl hl₀ hw in
theorem increment (j : ℕ) :
    distant (η := η) hA hu h w L V C Q₁ (layer hh 1 j
      (graph η hA hu h.margin.positive_outer w W)) =
      (∑ i ∈ box (level l m (j+1)), h.margin.gapRead hu hs η hA V U w Ω L i) -
      ∑ i ∈ box (level l m j), h.margin.gapRead hu hs η hA V U w Ω L i := by
  have hc := Full.chart hn ψ hA hu η o hy
  have he := graph_equivalent hc hr hA hu h w X D₀ W hW
  simp_rw [gap_actual hA hu h hs w L V X D₀ U hy hr hU]
  rw [distant_congr hc hr hA hu h w L V hh C he]
  exact finite_difference (Full.chart hn ψ hA h₁ η o hy) hc hr hA hu h hs w L V hV₀ ζ hh C
    hrat hl hl₀ hw hz j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Pattern
end
