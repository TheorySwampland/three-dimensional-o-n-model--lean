module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Both

/-! All orders of the marks of a label, split at the label: a path between two potentials is the
integral over the place of the label of the two paths on its sides, decay-vanish.md, section
five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory
open Mass (Space tours mem_tours sum_tours)
open scoped Classical ENNReal

variable {V : Type} {g : ℕ} {F F' : Space → ℝ≥0∞}

/-- The path split at one of its cells. -/
theorem passage_split (hF : Measurable F) (hF' : Measurable F') (l l' : List Cell) (x : Cell) :
    passage g F F' (l.reverse ++ x :: l') = ∫⁻ u, ENNReal.ofReal (bump g x u) *
      (relay g F l u * relay g F' l' u) := by
  induction l generalizing x l' with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, ih]
    have h1 := measurable_relay hF g l
    have h2 := measurable_relay hF' g l'
    have h3 : Measurable fun p : Space × Space => ENNReal.ofReal (bump g a p.1) * (relay g F l p.1 *
        (ENNReal.ofReal (bump g x p.2) * (ENNReal.ofReal (‖p.1 - p.2‖⁻¹) * relay g F' l' p.2))) :=
      ((measurable_bump g a).comp measurable_fst).mul ((h1.comp measurable_fst).mul
        (((measurable_bump g x).comp measurable_snd).mul (Measurable.mul (by fun_prop)
          (h2.comp measurable_snd))))
    have h4 (u : Space) : ENNReal.ofReal (bump g a u) * (relay g F l u * relay g F' (x :: l') u) =
        ∫⁻ y, ENNReal.ofReal (bump g a u) * (relay g F l u *
          (ENNReal.ofReal (bump g x y) * (ENNReal.ofReal (‖u - y‖⁻¹) * relay g F' l' y))) := by
      have h5 : Measurable fun y => ENNReal.ofReal (bump g x y) *
          (ENNReal.ofReal (‖u - y‖⁻¹) * relay g F' l' y) :=
        (measurable_bump g x).mul ((measurable_edge u).mul h2)
      rw [lintegral_const_mul _ (h5.const_mul _), lintegral_const_mul _ h5]
      rfl
    have h6 (y : Space) : ENNReal.ofReal (bump g x y) * (relay g F (a :: l) y * relay g F' l' y) =
        ∫⁻ u, ENNReal.ofReal (bump g a u) * (relay g F l u *
          (ENNReal.ofReal (bump g x y) * (ENNReal.ofReal (‖u - y‖⁻¹) * relay g F' l' y))) := by
      have h5 : Measurable fun u => ENNReal.ofReal (bump g a u) *
          (ENNReal.ofReal (‖y - u‖⁻¹) * relay g F l u) :=
        (measurable_bump g a).mul ((measurable_edge y).mul h1)
      rw [mul_comm (relay g F (a :: l) y), ← mul_assoc, relay, ← lintegral_const_mul _ h5]
      refine lintegral_congr fun u => ?_
      rw [norm_sub_rev y u]
      ring
    simp only [h4, h6]
    exact lintegral_lintegral_swap h3.aemeasurable

theorem mem_tours_iff {n : ℕ} {S : Finset V} (hn : S.card = n) {l : List V} :
    l ∈ tours n S ↔ l.Nodup ∧ ∀ u, u ∈ l ↔ u ∈ S := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := mem_tours hn h
    refine ⟨?_, h2⟩
    have h3 : l.toFinset = S := by ext u; rw [List.mem_toFinset, h2]
    exact Multiset.coe_nodup.mp (Multiset.toFinset_card_eq_card_iff_nodup.mp (by
      rw [List.toFinset_coe, h3, hn, Multiset.coe_card, h1]))
  · rintro ⟨h1, h2⟩
    induction l generalizing n S with
    | nil =>
      have h3 : S = ∅ := eq_empty_of_forall_notMem fun u hu => by simpa using (h2 u).mpr hu
      subst h3
      obtain rfl : n = 0 := by simpa using hn.symm
      exact mem_singleton_self _
    | cons v l ih =>
      obtain ⟨hv, hl⟩ := List.nodup_cons.mp h1
      have hvS : v ∈ S := (h2 v).mp List.mem_cons_self
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by
        have := card_pos.mpr ⟨v, hvS⟩
        omega⟩
      refine mem_biUnion.mpr ⟨v, hvS, mem_image.mpr ⟨l, ih (by rw [card_erase_of_mem hvS]; omega) hl
        fun u => ?_, rfl⟩⟩
      rw [mem_erase, ← h2 u, List.mem_cons]
      constructor
      · intro hu
        exact ⟨fun h => hv (h ▸ hu), .inr hu⟩
      · rintro ⟨hne, h | h⟩
        exacts [absurd h hne, h]

theorem append_inj {r : V} {a a' b b' : List V} (ha : r ∉ a) (ha' : r ∉ a')
    (h : a ++ r :: b = a' ++ r :: b') : a = a' ∧ b = b' := by
  induction a generalizing a' with
  | nil =>
    match a' with
    | [] => exact ⟨rfl, (List.cons.inj h).2⟩
    | c :: a' => exact absurd (List.cons.inj h).1 fun h => ha' (h ▸ List.mem_cons_self)
  | cons c a ih =>
    match a' with
    | [] => exact absurd (List.cons.inj h).1 fun h => ha (h ▸ List.mem_cons_self)
    | c' :: a' =>
      obtain ⟨h1, h2⟩ := List.cons.inj h
      obtain ⟨h3, h4⟩ := ih (fun h => ha (List.mem_cons_of_mem _ h))
        (fun h => ha' (List.mem_cons_of_mem _ h)) h2
      exact ⟨by rw [h1, h3], h4⟩

/-- An order of all marks is an order of the marks before and one of those after the label. -/
theorem sum_split {M : Type*} [AddCommMonoid M] {S : Finset V} {r : V} (hr : r ∉ S)
    (f : List V → M) : ∑ l ∈ tours (S.card + 1) (insert r S), f l =
      ∑ A ∈ S.powerset, ∑ l ∈ tours A.card A, ∑ l' ∈ tours (S \ A).card (S \ A),
        f (l.reverse ++ r :: l') := by
  rw [sum_sigma', sum_sigma']
  symm
  refine sum_bij (fun p _ => p.1.2.reverse ++ r :: p.2) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨⟨A, l⟩, l'⟩ hp
    obtain ⟨hp, hl'⟩ := mem_sigma.mp hp
    obtain ⟨hA, hl⟩ := mem_sigma.mp hp
    dsimp only at hl hl' hA
    obtain ⟨h1, h2⟩ := (mem_tours_iff rfl).mp hl
    obtain ⟨h3, h4⟩ := (mem_tours_iff rfl).mp hl'
    have hAS := mem_powerset.mp hA
    refine (mem_tours_iff (card_insert_of_notMem hr)).mpr ⟨?_, fun u => ?_⟩
    · refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr h1, List.nodup_cons.mpr
        ⟨fun h => hr (mem_sdiff.mp ((h4 r).mp h)).1, h3⟩, ?_⟩
      intro a ha b hb hab
      subst hab
      have ha' := (h2 a).mp (List.mem_reverse.mp ha)
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hr (hAS ha')
      · exact (mem_sdiff.mp ((h4 a).mp hb)).2 ha'
    · rw [List.mem_append, List.mem_reverse, List.mem_cons, h2, h4, mem_insert, mem_sdiff]
      constructor
      · rintro (h | h | h)
        exacts [.inr (hAS h), .inl h, .inr h.1]
      · rintro (h | h)
        · exact .inr (.inl h)
        · by_cases hu : u ∈ A
          exacts [.inl hu, .inr (.inr ⟨h, hu⟩)]
  · rintro ⟨⟨A, l⟩, l'⟩ hp ⟨⟨B, m⟩, m'⟩ hq h
    obtain ⟨hp, hl'⟩ := mem_sigma.mp hp
    obtain ⟨hA, hl⟩ := mem_sigma.mp hp
    obtain ⟨hq, hm'⟩ := mem_sigma.mp hq
    obtain ⟨hB, hm⟩ := mem_sigma.mp hq
    dsimp only at hl hl' hm hm' hA hB h
    have h1 := ((mem_tours_iff rfl).mp hl).2
    have h2 := ((mem_tours_iff rfl).mp hm).2
    obtain ⟨h3, rfl⟩ := append_inj
      (fun h => hr (mem_powerset.mp hA ((h1 r).mp (List.mem_reverse.mp h))))
      (fun h => hr (mem_powerset.mp hB ((h2 r).mp (List.mem_reverse.mp h)))) h
    obtain rfl := List.reverse_injective h3
    obtain rfl : A = B := by ext u; rw [← h1, ← h2]
    rfl
  · intro l hl
    obtain ⟨h1, h2⟩ := (mem_tours_iff (card_insert_of_notMem hr)).mp hl
    obtain ⟨a, b, rfl⟩ := List.append_of_mem ((h2 r).mpr (mem_insert_self r S))
    obtain ⟨h3, h4, h5⟩ := List.nodup_append.mp h1
    obtain ⟨h6, h7⟩ := List.nodup_cons.mp h4
    have hra : r ∉ a := fun h => h5 r h r List.mem_cons_self rfl
    have hsub (u : V) (hu : u ∈ a ∨ u ∈ b) : u ∈ S := by
      have h8 := (h2 u).mp (by rcases hu with h | h <;> simp [h])
      refine (mem_insert.mp h8).resolve_left fun h => ?_
      subst h
      exact hu.elim hra h6
    refine ⟨⟨⟨a.toFinset, a.reverse⟩, b⟩, mem_sigma.mpr ⟨mem_sigma.mpr ⟨mem_powerset.mpr fun u hu =>
      hsub u (.inl (List.mem_toFinset.mp hu)), (mem_tours_iff rfl).mpr ⟨List.nodup_reverse.mpr h3,
        fun u => by simp⟩⟩, (mem_tours_iff rfl).mpr ⟨h7, fun u => ?_⟩⟩, by simp⟩
    rw [mem_sdiff, List.mem_toFinset]
    constructor
    · intro hu
      exact ⟨hsub u (.inr hu), fun h => h5 u h u (List.mem_cons_of_mem _ hu) rfl⟩
    · rintro ⟨hu, hua⟩
      have h8 := (h2 u).mpr (mem_insert_of_mem hu)
      rcases List.mem_append.mp h8 with h | h
      · exact absurd h hua
      · exact (List.mem_cons.mp h).resolve_left fun h => hr (h ▸ hu)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
