module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Stable.Graph
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Stable.Root
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Definition

/-! A positive mass stays positive when one positive label is removed. Otherwise the
exchange of this label with the empty table, reconnect/exchange.md (1), would make the
larger mass vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Row

open Product Finset
open Duration.Stable (part rayleigh_part part_nonneg part_card exchange_root)
open LayerBridge.Capacity (exchange continuous_exchange)

variable {I E : Type} [Fintype I] [Fintype E] [Nonempty I] {N : ℕ+} {i j : Fin N} {u v : E → I}
  {J : E → ℝ} {P : Multiset (I → ℝ)} {W p : I → ℝ}

/-- One distinguished positive label, `k` further ones, and `k + 1` negative labels. -/
abbrev Slot (k : ℕ) := Option (Fin k) ⊕ Fin (k + 1)

omit [Nonempty I] in
theorem table_empty (u v : E → I) (J : E → ℝ) (i j : Fin N) : table u v J i j 0 0 = 1 := by
  simp [table, labels, LayerBridge.Capacity.mean_const
    (continuous_exchange (u := u) (v := v) (J := J) N)]

theorem mass_pos (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hW : 0 ≤ W) (hp : 0 ≤ p)
    (hP : ∀ g ∈ P, 0 ≤ g) (h : 0 < mass u v J i j W (p ::ₘ P)) : 0 < mass u v J i j W P := by
  induction P using Quotient.inductionOn with | _ L
  let k := L.length
  let w : (Slot k) → I → ℝ := Sum.elim (fun a => a.elim p fun b => L.get b) fun _ => W
  let s : (Slot k) → Bool := Sum.elim (fun _ => true) fun _ => false
  let f := part u v J i j w s 0 0 univ
  have hw (l : (Slot k)) : 0 ≤ w l := by
    rcases l with (_ | b) | b
    · exact hp
    · exact hP _ (List.get_mem L b)
    · exact hW
  have h0 : 0 ≤ f := fun S => part_nonneg hij hJ hw (by simp) (by simp) _ S
  have hget : (univ : Finset (Fin k)).val.map (fun b => L.get b) = (L : Multiset (I → ℝ)) := by
    rw [Fin.univ_val_map]
    exact congrArg _ (List.ofFn_get L)
  have hF (X : Finset (Option (Fin k))) (Y : Finset (Fin (k + 1))) : f (X.disjSum Y) =
      table u v J i j (X.val.map fun a => w (.inl a)) (Multiset.replicate Yᶜ.card W) := by
    have e1 : ((X.disjSum Y).filter fun l => s l = true) = X.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext l
      rcases l with l | l <;> simp [s]
    have e2 : ((univ \ X.disjSum Y).filter fun l => s l = false) =
        Yᶜ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext l
      rcases l with l | l <;> simp [s]
    simp only [f, part, e1, e2, zero_add, map_val, Multiset.map_map, Function.comp_def,
      Function.Embedding.coeFn_mk]
    congr 1
    simp only [w, Sum.elim_inr]
    rw [Multiset.map_const', card_val]
  have hsome : (univ.erase none : Finset (Option (Fin k))) = univ.map Function.Embedding.some := by
    ext l
    rcases l with _ | l <;> simp
  have hrest : ((univ.erase none : Finset (Option (Fin k))).val.map fun a => w (.inl a)) =
      (L : Multiset (I → ℝ)) := by
    rw [hsome, map_val, Multiset.map_map]
    exact hget
  let A : Finset (Slot k) := (univ : Finset (Option (Fin k))).disjSum ∅
  have hAc : Aᶜ = (∅ : Finset (Option (Fin k))).disjSum univ := by
    ext l
    rcases l with l | l <;> simp [A]
  have hA : f A = table u v J i j (p ::ₘ (L : Multiset (I → ℝ))) (Multiset.replicate (k + 1) W) := by
    rw [hF, ← insert_erase (mem_univ (none : Option (Fin k))),
      insert_val_of_notMem (notMem_erase none _), Multiset.map_cons, hrest, compl_empty, card_univ,
      Fintype.card_fin]
    rfl
  have hB : f Aᶜ = 1 := by
    rw [hAc, hF, compl_univ, card_empty, Multiset.replicate_zero, empty_val, Multiset.map_zero,
      table_empty]
  have hC (b : (Slot k)) (hb : b ∈ Aᶜ) : f (insert b (A.erase (.inl none))) =
      table u v J i j L (Multiset.replicate k W) := by
    rcases b with b | b
    · simp [A] at hb
    have he : insert (Sum.inr b) (A.erase (.inl none)) =
        (univ.erase none : Finset (Option (Fin k))).disjSum {b} := by
      ext l
      rcases l with l | l <;> simp [A]
    rw [he, hF, hrest, card_compl, card_singleton, Fintype.card_fin, Nat.add_sub_cancel]
  have hr := exchange_root (rayleigh_part (w := w) (s := s) hij hJ hw (D := 0) (M := 0) (by simp)
    (by simp)) h0 (fun S hS => part_card hij (subset_univ S) hS) (A := A) (a := .inl none)
      (by simp [A])
  change √(f A * f Aᶜ) ≤ ∑ b ∈ Aᶜ, √(f (insert b (A.erase (.inl none))) * _) at hr
  have hpos : 0 < table u v J i j (p ::ₘ (L : Multiset (I → ℝ))) (Multiset.replicate (k + 1) W) := by
    have hf : (0 : ℝ) < (k + 1).factorial := by exact_mod_cast (k + 1).factorial_pos
    have h' := h
    simp only [mass, Multiset.quot_mk_to_coe, Multiset.card_cons, Multiset.coe_card] at h'
    exact (div_pos_iff_of_pos_right hf).mp h'
  have hn : 0 ≤ table u v J i j L (Multiset.replicate k W) :=
    table_nonneg hij hJ hP fun g hg => (Multiset.eq_of_mem_replicate hg) ▸ hW
  have hlt : 0 < table u v J i j L (Multiset.replicate k W) := by
    refine hn.lt_of_ne' fun hz => ?_
    rw [Finset.sum_eq_zero fun b hb => by rw [hC b hb, hz, zero_mul, Real.sqrt_zero], hA, hB,
      mul_one] at hr
    exact (Real.sqrt_pos.mpr hpos).not_ge hr
  simp only [mass, Multiset.quot_mk_to_coe, Multiset.coe_card]
  exact div_pos hlt (by exact_mod_cast Nat.factorial_pos _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Row
end
