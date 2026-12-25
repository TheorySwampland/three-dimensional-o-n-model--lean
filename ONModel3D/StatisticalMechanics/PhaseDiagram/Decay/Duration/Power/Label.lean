module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Definition

/-! The exchange with constant one for multisets of labels, reconnect/exchange.md (1). One
positive label of the first table moves together with a negative label of the
first table or in exchange for a positive label of the second table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power

open MeasureTheory

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {α : Type} [DecidableEq α] {f g : α → Window}

theorem map_disjSum {β γ δ : Type} (S : Finset β) (T : Finset γ) (h : β ⊕ γ → δ) :
    (S.disjSum T).val.map h = S.val.map (h ∘ .inl) + T.val.map (h ∘ .inr) := by
  simp [Finset.val_disjSum, Multiset.disjSum]

omit [DecidableEq α] in
theorem windowed_flip (P M : Multiset Window) : windowed i j ν P M = windowed i j ν M P := by
  have h (σ : SpinConfiguration N) : spread i j P M σ = starRingEnd ℂ (spread i j M P σ) := by
    simp only [spread, map_mul, map_multiset_prod, Multiset.map_map, Function.comp_def,
      Complex.conj_conj]
    exact mul_comm _ _
  simp only [windowed, h, integral_conj, Complex.conj_re]

section Index

variable (f g) (x : α) {k l k' l' : ℕ} (p : Fin k → α) (m : Fin l → α) (p' : Fin k' → α)
  (m' : Fin l' → α)

abbrev Index (k l k' l' : ℕ) : Type := (Unit ⊕ (Fin k ⊕ Fin l')) ⊕ (Fin l ⊕ Fin k')

def label : Index k l k' l' → Window :=
  Sum.elim (Sum.elim (fun _ => f x) (Sum.elim (fun a => f (p a)) fun b => g (m' b)))
    (Sum.elim (fun b => g (m b)) fun a => f (p' a))

def sign (k l k' l' : ℕ) : Index k l k' l' → Bool :=
  Sum.elim (Sum.elim (fun _ => true) (Sum.elim (fun _ => true) fun _ => false))
    (Sum.elim (fun _ => false) fun _ => true)

/-- The labels present in one table of the exchange. -/
def pick (a : Finset Unit) (b : Finset (Fin k)) (c : Finset (Fin l')) (d : Finset (Fin l))
    (e : Finset (Fin k')) : Finset (Index k l k' l') :=
  (a.disjSum (b.disjSum c)).disjSum (d.disjSum e)

omit [DecidableEq α] in
theorem choice_pick (D E : Multiset Window) (a : Finset Unit) (b : Finset (Fin k))
    (c : Finset (Fin l')) (d : Finset (Fin l)) (e : Finset (Fin k')) :
    choice i j ν (label f g x p m p' m') (sign k l k' l') D E (pick a b c d e) =
      windowed i j ν (D + (a.val.map (fun _ => f x) + b.val.map (fun a => f (p a)) +
        e.val.map fun a => f (p' a)))
        (E + (cᶜ.val.map (fun b => g (m' b)) + dᶜ.val.map fun b => g (m b))) := by
  have h1 : (pick a b c d e).filter (fun u => sign k l k' l' u = true) = pick a b ∅ ∅ e := by
    ext u
    rw [Finset.mem_filter]
    rcases u with (u | u | u) | u | u <;> simp [pick, sign]
  have h2 : (pick a b c d e)ᶜ.filter (fun u => sign k l k' l' u = false) =
      pick ∅ ∅ cᶜ dᶜ ∅ := by
    ext u
    rw [Finset.mem_filter, Finset.mem_compl]
    rcases u with (u | u | u) | u | u <;> simp [pick, sign]
  rw [choice, h1, h2]
  simp only [pick, map_disjSum, label, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    Finset.empty_val, Multiset.map_zero, add_zero, zero_add, add_assoc]

end Index

omit [DecidableEq α] in
theorem exists_index (P : Multiset α) :
    ∃ (k : ℕ) (p : Fin k → α), (Finset.univ : Finset (Fin k)).val.map p = P :=
  ⟨P.toList.length, P.toList.get, by
    rw [Fin.univ_val_map]
    exact (congrArg _ (List.ofFn_get P.toList)).trans P.coe_toList⟩

theorem map_compl {k : ℕ} (p : Fin k → α) (h : α → Window) (a : Fin k) :
    ({a}ᶜ : Finset (Fin k)).val.map (fun a => h (p a)) =
      ((Finset.univ.val.map p).erase (p a)).map h := by
  have h2 : (Finset.univ : Finset (Fin k)) = insert a {a}ᶜ := by
    ext b
    simp
  rw [h2, Finset.insert_val_of_notMem (by simp), Multiset.map_cons, Multiset.erase_cons_head,
    Multiset.map_map]
  rfl

section Core

variable {k l k' l' : ℕ} (f g) (x : α) (p : Fin k → α) (m : Fin l → α) (p' : Fin k' → α)
  (m' : Fin l' → α)

/-- The exchange over index sets. -/
theorem exchange_index (hx : RootExchange i j ν) (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    (D E : Multiset Window) (hD : ∀ v ∈ D, 0 ≤ v) (hE : ∀ v ∈ E, 0 ≤ v)
    (hc : 1 + k + l' = l + k') :
    √(windowed i j ν (D + ({f x} + (Finset.univ.val.map p).map f)) (E + (Finset.univ.val.map m).map g) *
        windowed i j ν (D + (Finset.univ.val.map p').map f) (E + (Finset.univ.val.map m').map g)) ≤
      ∑ b, √(windowed i j ν (D + (Finset.univ.val.map p).map f)
          (E + ((Finset.univ.val.map m).erase (m b)).map g) *
        windowed i j ν (D + ({f x} + (Finset.univ.val.map p').map f))
          (E + ((Finset.univ.val.map m').map g + {g (m b)}))) +
      ∑ a, √(windowed i j ν (D + ((Finset.univ.val.map p).map f + {f (p' a)}))
          (E + (Finset.univ.val.map m).map g) *
        windowed i j ν (D + ({f x} + ((Finset.univ.val.map p').erase (p' a)).map f))
          (E + (Finset.univ.val.map m').map g)) := by
  let A : Finset (Index k l k' l') := pick Finset.univ Finset.univ Finset.univ ∅ ∅
  have hA : Aᶜ = pick ∅ ∅ ∅ Finset.univ Finset.univ := by
    ext u
    rcases u with (u | u | u) | u | u <;> simp [A, pick]
  have hcard : A.card = Aᶜ.card := by
    rw [hA]
    simp only [A, pick, Finset.card_disjSum, Finset.card_univ, Finset.card_empty,
      Fintype.card_fin, Fintype.card_unit]
    omega
  have ha : (.inl (.inl ()) : Index k l k' l') ∈ A := by simp [A, pick]
  have hw (u : Index k l k' l') : 0 ≤ label f g x p m p' m' u := by
    rcases u with (u | u | u) | u | u
    · exact hf _
    · exact hf _
    · exact hg _
    · exact hg _
    · exact hf _
  have h3 := hx _ (label f g x p m p' m') (sign k l k' l') D E A hw hD hE hcard _ ha
  have hs (H : Index k l k' l' → ℝ) : ∑ b ∈ Aᶜ, H b =
      ∑ b : Fin l, H (.inr (.inl b)) + ∑ a : Fin k', H (.inr (.inr a)) := by
    rw [hA, pick, Finset.sum_disjSum, Finset.sum_disjSum, Finset.sum_disjSum, Finset.sum_disjSum]
    simp
  have e1 (b : Fin l) : insert (.inr (.inl b)) (A.erase (.inl (.inl ()))) =
      pick ∅ Finset.univ Finset.univ {b} ∅ := by
    ext u
    rcases u with (u | u | u) | u | u <;> simp [A, pick]
  have e2 (b : Fin l) : insert (.inl (.inl ())) (Aᶜ.erase (.inr (.inl b))) =
      pick Finset.univ ∅ ∅ {b}ᶜ Finset.univ := by
    ext u
    rcases u with (u | u | u) | u | u <;> simp [A, pick]
  have e3 (a : Fin k') : insert (.inr (.inr a)) (A.erase (.inl (.inl ()))) =
      pick ∅ Finset.univ Finset.univ ∅ {a} := by
    ext u
    rcases u with (u | u | u) | u | u <;> simp [A, pick]
  have e4 (a : Fin k') : insert (.inl (.inl ())) (Aᶜ.erase (.inr (.inr a))) =
      pick Finset.univ ∅ ∅ Finset.univ {a}ᶜ := by
    ext u
    rcases u with (u | u | u) | u | u <;> simp [A, pick]
  have hu {n : ℕ} (q : Fin n → α) (h : α → Window) :
      (Finset.univ.val.map q).map h = Finset.univ.val.map fun a => h (q a) := by
    rw [Multiset.map_map]
    rfl
  have h4 := h3.trans_eq (hs _)
  refine (le_of_eq ?_).trans (h4.trans_eq (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun b _ => ?_) (Finset.sum_congr rfl fun a _ => ?_)))
  · rw [hA, choice_pick, choice_pick, hu, hu, hu, hu]
    simp
  · rw [e1, e2, choice_pick, choice_pick, compl_compl, map_compl, hu, hu, hu]
    simp
  · rw [e3, e4, choice_pick, choice_pick, map_compl, hu, hu, hu]
    simp

end Core

/-- The exchange for labels in a type `α`, with positive windows `f` and negative windows `g`. -/
theorem exchange (hx : RootExchange i j ν)
    (hn : ∀ P M : Multiset α, P.card ≠ M.card → windowed i j ν (P.map f) (M.map g) = 0)
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) (G E P M P' M' : Multiset α) (x : α)
    {F : Multiset α → Multiset α → ℝ} (hF : ∀ P M, F P M = windowed i j ν (P.map f) (M.map g)) :
    √(F (G + x ::ₘ P) (E + M) * F (G + P') (E + M')) ≤
      (M.map fun y => √(F (G + P) (E + M.erase y) * F (G + x ::ₘ P') (E + y ::ₘ M'))).sum +
      (P'.map fun y => √(F (G + y ::ₘ P) (E + M) * F (G + x ::ₘ P'.erase y) (E + M'))).sum := by
  have hr : 0 ≤ (M.map fun y => √(F (G + P) (E + M.erase y) * F (G + x ::ₘ P') (E + y ::ₘ M'))).sum +
      (P'.map fun y => √(F (G + y ::ₘ P) (E + M) * F (G + x ::ₘ P'.erase y) (E + M'))).sum := by
    refine add_nonneg (Multiset.sum_nonneg fun t ht => ?_) (Multiset.sum_nonneg fun t ht => ?_)
    all_goals
      obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp ht
      exact Real.sqrt_nonneg _
  by_cases h1 : (G + x ::ₘ P).card = (E + M).card
  swap
  · simpa only [hF (G + x ::ₘ P), hn _ _ h1, zero_mul, Real.sqrt_zero] using hr
  by_cases h2 : (G + P').card = (E + M').card
  swap
  · simpa only [hF (G + P'), hn _ _ h2, mul_zero, Real.sqrt_zero] using hr
  obtain ⟨k, p, rfl⟩ := exists_index P
  obtain ⟨l, m, rfl⟩ := exists_index M
  obtain ⟨k', p', rfl⟩ := exists_index P'
  obtain ⟨l', m', rfl⟩ := exists_index M'
  simp only [Multiset.card_add, Multiset.card_cons, Multiset.card_map, Finset.card_val,
    Finset.card_univ, Fintype.card_fin] at h1 h2
  have h3 := exchange_index f g x p m p' m' hx hf hg (G.map f) (E.map g)
    (fun v hv => by obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hv; exact hf a)
    (fun v hv => by obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hv; exact hg a) (by omega)
  have hsum {n : ℕ} (q : Fin n → α) (h : α → ℝ) :
      ((Finset.univ.val.map q).map h).sum = ∑ b, h (q b) := by
    rw [Multiset.map_map]
    rfl
  rw [hsum, hsum]
  refine (le_of_eq ?_).trans (h3.trans_eq (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun b _ => ?_) (Finset.sum_congr rfl fun a _ => ?_)))
  · rw [hF, hF]
    simp only [Multiset.map_add, Multiset.map_singleton, ← Multiset.singleton_add]
  · rw [hF, hF]
    simp only [Multiset.map_add, Multiset.map_singleton, ← Multiset.singleton_add]
    rw [add_comm {g (m b)}]
  · rw [hF, hF]
    simp only [Multiset.map_add, Multiset.map_singleton, ← Multiset.singleton_add]
    rw [add_comm {f (p' a)}]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power
end
