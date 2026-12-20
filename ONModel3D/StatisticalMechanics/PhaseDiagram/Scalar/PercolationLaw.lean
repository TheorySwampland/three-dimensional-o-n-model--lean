module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.PercolationShift
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.GraphBox
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.BranchNull

/-! Uniqueness in the stationary two-line support, scalar-phase §4.2–4.3.
Opening a box converts any three surviving infinite components into a three-branch
event. Ergodicity is only used for the event that all infinite vertices communicate. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter MeasureTheory

private theorem open_box {ω ω' : Net} {r : ℕ}
    (hs : support ω' = support ω ∪ ↑(core r)) :
    network ω ≤ network ω' ∧ ((network ω').induce (box r : Set Site)).Connected ∧
      ∀ x y, x ∉ box r → y ∉ box r → ((network ω').Adj x y ↔ (network ω).Adj x y) := by
  have hle : network ω ≤ network ω' := graph_mono (hs ▸ Set.subset_union_left)
  refine ⟨hle, graph_box_connected (fun e hx hy => ?_), ?_⟩
  · rw [hs]
    exact Or.inr (mem_core.mpr ⟨hx, hy⟩)
  intro x y hx hy
  refine ⟨fun h => ?_, fun h => hle h⟩
  obtain ⟨e, he, hxy⟩ := graph_adj.mp h
  rw [hs] at he
  rcases he with he | he
  · exact graph_adj.mpr ⟨e, he, hxy⟩
  · obtain ⟨hu, hv⟩ := mem_core.mp he
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hx hu).elim
    · exact (hy hu).elim

private theorem eventually_enclosed (F : Finset (Sym2 Site)) :
    ∀ᶠ r : ℕ in atTop, ∀ e ∈ F, ∀ x y : Site, s(x,y) = e → x ∈ box r := by
  refine (eventually_all_finset F).mpr fun e _ => ?_
  induction e using Sym2.inductionOn with
  | _ u v =>
    filter_upwards [eventually_subset_box {u,v}] with r hr x y he
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hr (by simp)

private theorem no_three_after_deletion {ω : Net} {T : ℕ → Net → Net}
    (hs : ∀ r, support (T r ω) = support ω ∪ ↑(core r))
    (ht : ∀ r, ¬ Three (network (T r ω)) (box r : Set Site)) (F : Finset (Sym2 Site)) :
    ¬ ∃ u : Fin 3 → Site,
      (∀ k, InfiniteAt ((network ω).deleteEdges (F : Set _)) (u k)) ∧
      ∀ k l, k ≠ l → ¬ ((network ω).deleteEdges (F : Set _)).Reachable (u k) (u l) := by
  rintro ⟨u, hu, hn⟩
  obtain ⟨r, hr, hb⟩ := ((eventually_enclosed F).and
    (eventually_subset_box (Finset.univ.image u))).exists
  obtain ⟨hle, hc, he⟩ := open_box (hs r)
  have hl : (network ω).deleteEdges (F : Set _) ≤ network ω := SimpleGraph.deleteEdges_le _
  refine ht r (three_of_open (fun _ _ h => graph_step (hl h)) (box r).finite_toSet
    (hl.trans hle) hc ?_ u (fun k => ⟨hb (Finset.mem_image_of_mem u (Finset.mem_univ k)), hu k⟩) hn)
  intro x y hx hy
  rw [he x y hx hy, SimpleGraph.deleteEdges_adj]
  exact (and_iff_left (fun h => hx (hr _ h x y rfl))).symm

private def uniqueEvent : Set Net := {ω | ∀ x y, InfiniteAt (network ω) x →
  InfiniteAt (network ω) y → (network ω).Reachable x y}

private theorem uniqueEvent_measurable : MeasurableSet uniqueEvent := by
  simp only [uniqueEvent, imp_iff_not_or, Set.ofPred_forall, Set.ofPred_or]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
    (measurableSet_infiniteAt measurableSet_network_adj x).compl.union
      ((measurableSet_infiniteAt measurableSet_network_adj y).compl.union
        (measurableSet_reachable measurableSet_network_adj x y))

private theorem uniqueEvent_shift (z : Site) : shiftNet z ⁻¹' uniqueEvent = uniqueEvent := by
  ext ω
  change (∀ x y, InfiniteAt (network (shiftNet z ω)) x → InfiniteAt (network (shiftNet z ω)) y →
    (network (shiftNet z ω)).Reachable x y) ↔
      ∀ x y, InfiniteAt (network ω) x → InfiniteAt (network ω) y → (network ω).Reachable x y
  simp only [infiniteAt_shift, reachable_shift]
  constructor
  · intro h x y
    simpa using h (x - z) (y - z)
  · exact fun h x y => h (z + x) (z + y)

theorem network_three_null (μ : Measure Net) [IsProbabilityMeasure μ]
    (ht : ∀ z, MeasurePreserving (shiftNet z) μ μ) (r : ℕ) :
    μ {ω | Three (network ω) (box r : Set Site)} = 0 := by
  refine three_null μ network (fun _ => graph_step) r
    (fun _ => measurableSet_three measurableSet_network_adj _) ?_
  intro z
  rw [← (ht z).measure_preimage (measurableSet_three measurableSet_network_adj
    (box r : Set Site)).nullMeasurableSet]
  exact congrArg μ (Set.ext fun ω => (three_shift z ω (box r)).symm)

theorem ae_network (μ : Measure Net) [IsProbabilityMeasure μ]
    (ht : ∀ z, MeasurePreserving (shiftNet z) μ μ)
    (he : ∀ A, MeasurableSet A → (∀ z, shiftNet z ⁻¹' A = A) → μ A = 0 ∨ μ A = 1)
    (ho : ∀ r, ∃ T : Net → Net, (∀ ω, support (T ω) = support ω ∪ ↑(core r)) ∧
      Measurable T ∧ μ.map T ≪ μ) :
    ∀ᵐ ω ∂μ, (∀ x y, InfiniteAt (network ω) x → InfiniteAt (network ω) y →
      (network ω).Reachable x y) ∧
      (∀ F : Finset (Sym2 Site), ¬ ∃ u : Fin 3 → Site,
        (∀ k, InfiniteAt ((network ω).deleteEdges (F : Set _)) (u k)) ∧
        ∀ k l, k ≠ l → ¬ ((network ω).deleteEdges (F : Set _)).Reachable (u k) (u l)) := by
  choose T hs hm ha using ho
  have hq (r) : QuasiMeasurePreserving (T r) μ μ :=
    ⟨(hm r).aemeasurable, ha r⟩
  have hthree : ∀ᵐ ω ∂μ, ∀ r, ¬ Three (network (T r ω)) (box r : Set Site) := by
    refine ae_all_iff.mpr fun r => (hq r).ae (p := fun ω =>
      ¬ Three (network ω) (box r : Set Site)) ?_
    rw [ae_iff]
    simpa only [not_not] using network_three_null μ ht r
  have hu : uniqueEvent ∈ ae μ := by
    rcases he uniqueEvent uniqueEvent_measurable uniqueEvent_shift with hz | hone
    · have hn : ∀ᵐ ω ∂μ, ω ∉ uniqueEvent := by
        rw [ae_iff]
        simpa only [not_not, Set.ofPred_mem_eq] using hz
      have hn' : ∀ᵐ ω ∂μ, ∀ r, T r ω ∉ uniqueEvent :=
        ae_all_iff.mpr fun r => (hq r).ae hn
      obtain ⟨ω, hω, hω', hω''⟩ := (hn.and (hn'.and hthree)).exists
      change ¬ ∀ x y, InfiniteAt (network ω) x → InfiniteAt (network ω) y →
        (network ω).Reachable x y at hω
      push Not at hω
      obtain ⟨x, y, hx, hy, hxy⟩ := hω
      obtain ⟨r, hr⟩ := (eventually_subset_box {x,y}).exists
      obtain ⟨hle, hc, heq⟩ := open_box (hs r ω)
      have hf := no_three_after_deletion (T := T) (fun r => hs r ω) hω'' ∅
      rw [Finset.coe_empty, SimpleGraph.deleteEdges_empty] at hf
      exact (hω' r (unique_of_open_two hle hc heq hf (hr (by simp)) (hr (by simp))
        hx hy hxy)).elim
    · exact (mem_ae_iff_prob_eq_one uniqueEvent_measurable).mpr hone
  filter_upwards [hu, hthree] with ω hω hω'
  exact ⟨hω, no_three_after_deletion (T := T) (fun r => hs r ω) hω'⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
