module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Pattern.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Probe.Replace


/-! The finite packed word evaluated at either jet order agrees with the original analytic inputs modulo exterior measurements. -/

@[expose] public section
noncomputable section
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
    (hu₀ : 0 < u)

def graph (η : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2) (hu₀ : 0 < u)
    (w : Letter.Pattern A) (W : Values n (A → Mass F u)) :=
  multiply n (((chamber F hu₀ w.1 0).layout hu).product η hA hu)
    (fun i => letter W (Probe.labels w i))

def tuple (w : Letter.Pattern A) (X : A → Mass F q)
    (D₀ : Values n (A → Mass F u)) (i : Fin w.1.card) : Echo.Joint F q u n :=
  (X (Probe.labels w i),letter D₀ (Probe.labels w i))


theorem graph_pure {l : ℕ} :
    graph η hA hu h.margin.positive_outer w (Power.pure (n := l) 1 (widen h₂ η ∘ X)) =
      Power.pure 1 (packed hA hu h w η (tuple w X D₀)) :=
  Level.constant_product ((Chamber.layout G hu).product η hA hu) l _

theorem score_eq :
    score hA hu h w L P₂ η (tuple w X D₀) = L (Jet.dot n (pair (P₂ Placement.empty)
      (graph η hA hu h.margin.positive_outer w (Power.pure 1 (widen h₂ η ∘ X))))) := by
  rw [graph_pure hA hu h w X D₀,Level.pure_pair]
  rfl


include p' r in
theorem graph_equivalent (hW : W - Power.pure 1 (widen h₂ η ∘ X) ∈ letterKernel P₁) :
    graph η hA hu h.margin.positive_outer w W -
      Power.pure 1 (packed hA hu h w η (tuple w X D₀)) ∈ kernel P₁ := by
  rw [← graph_pure]
  exact Level.word p' p' r.low (Chamber.layout G hu) hA hu hW (Probe.labels w)

include p₂ r in
theorem target (hW : W' - Power.pure 1 (widen h₂ η ∘ X) ∈ letterKernel P₂) :
    L (Jet.dot n (pair (P₂ Placement.empty) (graph η hA hu h.margin.positive_outer w W'))) =
      score hA hu h w L P₂ η (tuple w X D₀) := by
  have he := mem_kernel.mp
    (Level.word p₂ p₂ r.high (Chamber.layout G hu) hA hu hW (Probe.labels w)) _ (Full.exterior_empty F u)
  rw [pair_sub,sub_eq_zero] at he
  rw [score_eq]
  exact congrArg L (congrArg (Jet.dot n) he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Pattern
end
