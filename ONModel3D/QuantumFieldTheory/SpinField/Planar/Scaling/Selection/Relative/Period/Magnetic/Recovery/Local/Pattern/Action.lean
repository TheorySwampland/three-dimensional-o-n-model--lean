module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Pattern.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Forcing


/-! Replace the actual derivative trajectory and the ordinary finite words in each measured contribution. -/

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

include hr hy

include hU in
theorem gap_actual (i : Site) :
    h.margin.gapRead hu hs η hA V U w Ω L i = gap hA hu h hs w L V Q₁ η ζ i := by
  have he := Level.window (Full.chart hn ψ hA h₁ η o hy) (Full.chart hn ψ hA hu η o hy)
    hr.low hA h₁ (h.margin.stripWindow hu hs w i) V
    (U := fun j => letter U (Probe.labels w j))
    (W := fun j => letter (Power.pure 1 X) (Probe.labels w j))
    (fun j => mem_letterKernel.mp hU (Probe.labels w j))
  have hh := mem_kernel.mp he _ (Full.exterior_empty F u)
  rw [pair_sub,sub_eq_zero,Full.read_empty hA hu η o hn ψ hy] at hh
  exact congrArg L hh

include hW hE in
theorem probe_actual (j : Fin w.1.card) :
    insertion η hA hu h.margin.positive_outer W w Ω L (w.1.equivFin.symm j).val E =
      L (pair (Q₁ Placement.empty) (Echo.child (Chamber.layout G hu) hA hu h₂ η ζ j)) := by
  rw [Probe.replace η hA hu h.margin.positive_outer w L hy (Full.chart hn ψ hA hu η o hy)
    hr.low (U := W) (V := Power.pure 1 X₁) (D := E) (E := D₀) hW hE, insertion_mem η hA hu h.margin.positive_outer _ w Ω L
    (w.1.equivFin.symm j).property,Probe.occupied_apply,Subtype.coe_eta,Equiv.apply_symm_apply,
    Full.read_empty hA hu η o hn ψ hy]
  refine congrArg L (congrArg (fun v => read v Ω) ?_)
  exact Level.one_slot ((Chamber.layout G hu).product η hA hu) j (fun i => X₁ (Probe.labels w i))
    (letter D₀ (Probe.labels w j))

include hW hE in
theorem marked_actual :
    HasSum (fun i => insertion η hA hu h.margin.positive_outer W w Ω L i E)
      (marked hA hu h w L Q₁ η ζ) := by
  let f (i : Site) := insertion η hA hu h.margin.positive_outer W w Ω L i E
  have he : marked hA hu h w L Q₁ η ζ = ∑ i ∈ w.1, f i := by
    refine Eq.trans ?_ (Finset.sum_attach w.1 f)
    refine Eq.trans ?_ (w.1.equivFin.symm.sum_comp (fun i => f i.val))
    rw [marked]
    exact Finset.sum_congr rfl fun j _ =>
      (probe_actual hA hu h w L X D₀ W E hy hr hW hE j).symm
  rw [he]
  exact hasSum_sum_of_ne_finset_zero fun i hi => by
    rw [insertion_out η hA hu h.margin.positive_outer W w Ω L hi]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Pattern
end
