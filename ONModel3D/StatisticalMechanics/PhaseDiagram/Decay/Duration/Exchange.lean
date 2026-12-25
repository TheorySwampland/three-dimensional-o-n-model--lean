module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Limit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Stable.Graph
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Stable.Root

/-! The exchange of one label with constant one in a boundary state,
reconnect/exchange.md (1), from the finite tori. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open MeasureTheory Filter
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {L : Type} [Fintype L] [DecidableEq L]

/-- The finite tables of labels with fixed signs on the dyadic tori. -/
def torusChoice (i j : Fin N) (β : ℝ) (w : L → Window) (s : L → Bool) (D E : Multiset Window)
    (k : ℕ) (S : Finset L) : ℝ :=
  Stable.part Prod.fst (torusTarget (dyadicProjection k)) (fun _ => β) i j
    (fun l => push (dyadicProjection k) (w l)) s (D.map (push (dyadicProjection k)))
    (E.map (push (dyadicProjection k))) Finset.univ S

theorem tendsto_choice (h : Threshold.BoundaryState β ν) (w : L → Window) (s : L → Bool)
    (D E : Multiset Window) (S : Finset L) :
    Tendsto (fun k => torusChoice i j β w s D E k S) atTop (𝓝 (choice i j ν w s D E S)) := by
  have ht := tendsto_table (i := i) (j := j) h (D + (S.filter fun l => s l = true).val.map w)
    (E + (Sᶜ.filter fun l => s l = false).val.map w)
  simpa only [choice, torusChoice, Stable.part, Multiset.map_add, Multiset.map_map, Function.comp_def,
    Finset.compl_eq_univ_sdiff] using ht

section torus

variable {w : L → Window} {s : L → Bool} {D E : Multiset Window} (hβ : 0 ≤ β) (hij : i ≠ j)
  (hw : ∀ l, 0 ≤ w l) (hD : ∀ v ∈ D, 0 ≤ v) (hE : ∀ v ∈ E, 0 ≤ v) (k : ℕ)
include hβ hij hw hD hE

theorem torusChoice_nonneg (S : Finset L) : 0 ≤ torusChoice i j β w s D E k S := by
  refine Stable.part_nonneg hij (fun _ => hβ) (fun l => push_nonneg _ (hw l)) ?_ ?_ _ _
  · intro f hf
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hf
    exact push_nonneg _ (hD v hv)
  · intro f hf
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hf
    exact push_nonneg _ (hE v hv)

theorem torusChoice_rayleigh : Stable.Rayleigh (torusChoice i j β w s D E k) := by
  refine Stable.rayleigh_part hij (fun _ => hβ) (fun l => push_nonneg _ (hw l)) ?_ ?_
  · intro f hf
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hf
    exact push_nonneg _ (hD v hv)
  · intro f hf
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hf
    exact push_nonneg _ (hE v hv)

end torus

/-- The exchange of one label with constant one. The two sets need not have the
same number of elements, since the products of tables vanish otherwise. -/
theorem choice_exchange (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {w : L → Window}
    {s : L → Bool} {D E : Multiset Window} (hw : ∀ l, 0 ≤ w l) (hD : ∀ v ∈ D, 0 ≤ v)
    (hE : ∀ v ∈ E, 0 ≤ v) {A : Finset L} {a : L} (ha : a ∈ A) :
    √(choice i j ν w s D E A * choice i j ν w s D E Aᶜ) ≤
      ∑ b ∈ Aᶜ, √(choice i j ν w s D E (insert b (A.erase a)) *
        choice i j ν w s D E (insert a (Aᶜ.erase b))) := by
  have ht (S) := tendsto_choice (i := i) (j := j) h w s D E S
  refine le_of_tendsto_of_tendsto' ((ht _).mul (ht _)).sqrt
    (tendsto_finsetSum _ fun b _ => ((ht _).mul (ht _)).sqrt) fun k => ?_
  exact Stable.exchange_root (torusChoice_rayleigh h.pos.le hij hw hD hE k)
    (fun S => torusChoice_nonneg h.pos.le hij hw hD hE k S)
    (fun S hS => Stable.part_card hij (Finset.subset_univ S) hS) ha

/-- reconnect/exchange.md (1). -/
theorem root_exchange (h : Threshold.BoundaryState β ν) (hij : i ≠ j) : RootExchange i j ν :=
  fun _ _ _ _ _ _ _ _ hw hD hE _ _ ha => choice_exchange h hij hw hD hE ha

/-- Every table of nonnegative windows is nonnegative. -/
theorem windowed_nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {P M : Multiset Window}
    (hP : ∀ v ∈ P, 0 ≤ v) (hM : ∀ v ∈ M, 0 ≤ v) : 0 ≤ windowed i j ν P M := by
  refine ge_of_tendsto' (tendsto_table h P M) fun k =>
    Product.table_nonneg hij (fun _ => h.pos.le) (fun f hf => ?_) fun f hf => ?_
  · obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hf
    exact push_nonneg _ (hP v hv)
  · obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hf
    exact push_nonneg _ (hM v hv)

/-- A table vanishes unless the two signs are equally numerous. -/
theorem windowed_unbalanced (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {P M : Multiset Window}
    (hc : P.card ≠ M.card) : windowed i j ν P M = 0 :=
  tendsto_nhds_unique (tendsto_table h P M) (by
    simp only [Product.table_zero hij (P := P.map _) (M := M.map _)
      (by simpa only [Multiset.card_map] using hc)]
    exact tendsto_const_nhds)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
