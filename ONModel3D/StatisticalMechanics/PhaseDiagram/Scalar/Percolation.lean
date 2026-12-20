module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.ErgodicSpace
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Graph
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.BranchOpen

/-! Measurable component events of the two-line support, scalar-phase §4.2–4.3. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open MeasureTheory Branch

def support (ω : Net) : Set LatticeBond := {e | ω.1 e ≠ 0 ∨ ω.2 e ≠ 0}

def network (ω : Net) : SimpleGraph Site := graph (support ω)

theorem measurableSet_support (e : LatticeBond) : MeasurableSet {ω | e ∈ support ω} :=
  (((measurable_pi_apply e).comp (measurable_fst : Measurable (@Prod.fst Line Line)))
    (measurableSet_singleton 0)).compl.union
  (((measurable_pi_apply e).comp (measurable_snd : Measurable (@Prod.snd Line Line)))
    (measurableSet_singleton 0)).compl

theorem measurableSet_network_adj (x y : Site) : MeasurableSet {ω | (network ω).Adj x y} := by
  simp only [network, graph_adj, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun e => (measurableSet_support e).inter (MeasurableSet.const _)

section Measurable

variable {Ω V : Type*} [MeasurableSpace Ω] [Countable V]

private def steps (G : SimpleGraph V) (x : V) : ℕ → V → Prop
  | 0, y => x = y
  | n+1, y => ∃ u, steps G x n u ∧ G.Adj u y

omit [Countable V] in
private theorem reachable_steps (G : SimpleGraph V) (x y : V) :
    G.Reachable x y ↔ ∃ n, steps G x n y := by
  constructor
  · rw [SimpleGraph.reachable_iff_reflTransGen]
    intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail u v _ huv ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n+1, u, hn, huv⟩
  · rintro ⟨n, hn⟩
    induction n generalizing y with
    | zero =>
      change x = y at hn
      exact hn ▸ .rfl
    | succ n ih =>
      obtain ⟨u, hu, huv⟩ := hn
      exact (ih u hu).trans huv.reachable

theorem measurableSet_reachable {G : Ω → SimpleGraph V}
    (hm : ∀ x y, MeasurableSet {ω | (G ω).Adj x y}) (x y : V) :
    MeasurableSet {ω | (G ω).Reachable x y} := by
  simp only [reachable_steps, Set.ofPred_exists]
  refine MeasurableSet.iUnion fun n => ?_
  induction n generalizing y with
  | zero => exact MeasurableSet.const (x = y)
  | succ n ih =>
    simp only [steps, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun u => (ih u).inter (hm u y)

omit [Countable V] in
private theorem infinite_iff (P : V → Prop) :
    Set.Infinite {x | P x} ↔ ∀ s : Finset V, ∃ x, P x ∧ x ∉ s := by
  constructor
  · exact fun h s => h.exists_notMem_finset s
  · intro h hf
    obtain ⟨x, hx, hn⟩ := h hf.toFinset
    exact hn (hf.mem_toFinset.mpr hx)

theorem measurableSet_infinite {P : Ω → V → Prop}
    (hm : ∀ x, MeasurableSet {ω | P ω x}) :
    MeasurableSet {ω | Set.Infinite {x | P ω x}} := by
  simp only [infinite_iff, Set.ofPred_forall, Set.ofPred_exists]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun x =>
    (hm x).inter (MeasurableSet.const _)

theorem measurableSet_infiniteAt {G : Ω → SimpleGraph Site}
    (hm : ∀ x y, MeasurableSet {ω | (G ω).Adj x y}) (x : Site) :
    MeasurableSet {ω | InfiniteAt (G ω) x} :=
  measurableSet_infinite (measurableSet_reachable hm x)

theorem measurableSet_three {G : Ω → SimpleGraph Site}
    (hm : ∀ x y, MeasurableSet {ω | (G ω).Adj x y}) (D : Set Site) :
    MeasurableSet {ω | Three (G ω) D} := by
  have hr (U : Set Site) (x y : U) :
      MeasurableSet {ω | ((G ω).induce U).Reachable x y} :=
    measurableSet_reachable (G := fun ω => (G ω).induce U)
      (fun a b => hm a.val b.val) x y
  have ha (x y : Site) : MeasurableSet {ω | Avoid (G ω) D x y} := by
    simp only [Avoid, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun hx => MeasurableSet.iUnion fun hy =>
      hr Dᶜ ⟨x, hx⟩ ⟨y, hy⟩
  have hc : MeasurableSet {ω | ((G ω).induce D).Connected} := by
    simp only [SimpleGraph.connected_iff_exists_forall_reachable, Set.ofPred_exists,
      Set.ofPred_forall]
    exact MeasurableSet.iUnion fun x => MeasurableSet.iInter (hr D x)
  simp only [Three, Set.ofPred_and, Set.ofPred_exists, Set.ofPred_forall]
  refine hc.inter ?_
  refine MeasurableSet.iUnion fun u => (MeasurableSet.const (u ∈ D)).inter ?_
  refine MeasurableSet.iUnion fun b => MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun k => (measurableSet_reachable hm u (b k).val).inter
      (measurableSet_infinite (ha (b k).val))
  · exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun l =>
      MeasurableSet.iInter fun _ => (hr Dᶜ (b k) (b l)).compl

end Measurable

theorem measurableSet_delete_adj (F : Set (Sym2 Site)) (x y : Site) :
    MeasurableSet {ω | ((network ω).deleteEdges F).Adj x y} := by
  simp only [SimpleGraph.deleteEdges_adj, Set.ofPred_and]
  exact (measurableSet_network_adj x y).inter (MeasurableSet.const (s(x,y) ∉ F))

theorem measurableSet_delete_reachable (F : Set (Sym2 Site)) (x y : Site) :
    MeasurableSet {ω | ((network ω).deleteEdges F).Reachable x y} :=
  measurableSet_reachable (measurableSet_delete_adj F) x y

theorem measurableSet_delete_infiniteAt (F : Set (Sym2 Site)) (x : Site) :
    MeasurableSet {ω | InfiniteAt ((network ω).deleteEdges F) x} :=
  measurableSet_infiniteAt (measurableSet_delete_adj F) x

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
