module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Order

/-! A bounded active set is found by a bounded number of neighbor steps, even along an irregular chart boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach

open Finset Filter Shield.Frontier.Letter
open Real (exp log)
open Joining.Precision.Partition (next count_next added_next free free_disjoint)
open scoped Classical Topology

variable {I : Type} {E F : I → Finset I} {R T V : Finset I}

theorem reachable (h : Attached E R V) (W : ℕ → Set I) (hm : Monotone W)
    {n k : ℕ} (hr : (R : Set I) ⊆ W n)
    (he : ∀ j < k, ∀ i ∈ W j, (E i : Set I) ⊆ W (j+1))
    (hk : n+V.card ≤ k) : (V : Set I) ⊆ W k := by
  induction V using Finset.strongInductionOn generalizing R n with
  | _ V ih =>
    by_cases hv : V.Nonempty
    · obtain ⟨i,hi,hr'⟩ := h V Subset.rfl hv
      have hu : i ∈ R := hr'.resolve_right fun ⟨_,ha,hb,_⟩ => hb ha
      let v := V.erase i
      have hs : v ⊂ V := erase_ssubset hi
      have hc : v.card < V.card := card_lt_card hs
      have hv' : Attached E (R ∪ E i) v := by
        have ha : Attached E R (insert i v) := by rwa [show insert i v = V from insert_erase hi]
        exact ha.rest
      have hx : (↑(R ∪ E i) : Set I) ⊆ W (n+1) := by
        rw [coe_union]
        exact Set.union_subset (hr.trans (hm (Nat.le_succ _))) (he n (by omega) i (hr hu))
      have ha := ih v hs hv' hx (by omega)
      intro j hj
      by_cases hj' : j = i
      · subst j
        exact hm (by omega : n ≤ k) (hr hu)
      exact ha (mem_erase.mpr ⟨hj',hj⟩)
    rw [not_nonempty_iff_eq_empty.mp hv,coe_empty]
    exact Set.empty_subset _

theorem transport (h : Attached E R V)
    (hr : ∀ i ∈ V, i ∈ R → i ∈ T)
    (he : ∀ i ∈ V, ∀ j ∈ V, j ∈ E i → j ∈ F i) : Attached F T V := by
  intro U hu hn
  obtain ⟨i,hi,ht⟩ := h U hu hn
  refine ⟨i,hi,ht.imp (hr i (hu hi)) ?_⟩
  rintro ⟨j,hj,hj',he'⟩
  exact ⟨j,hj,hj',he j hj i (hu hi) he'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach
end
