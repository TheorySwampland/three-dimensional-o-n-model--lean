module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Animal.Frontier

/-! Enumerate all possible occupied sets by a deterministic queue of
yes/no queries. Each accepted site pays for at most one new neighbourhood.
Repeated queries of rejected sites do not affect the counting estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Animal

open Critical NonGaussian MeasureTheory Filter

def scan : ℕ → Finset Site → Finset Site → Finset (Finset Site)
  | 0, U, _ => {U}
  | n+1, U, F => if h : F.Nonempty then
      let x := h.choose
      scan n U (F.erase x) ∪ scan n (insert x U) (F.erase x ∪ vicinity 8 x)
    else {U}

theorem card_scan (n : ℕ) (U F : Finset Site) : (scan n U F).card ≤ 2^n := by
  induction n generalizing U F with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan]
    split
    · exact (Finset.card_union_le _ _).trans ((Nat.add_le_add (ih _ _) (ih _ _)).trans_eq
        (by rw [pow_succ,mul_two]))
    · rw [Finset.card_singleton]
      exact Nat.one_le_pow _ _ (by decide)

private def Ready (S U F : Finset Site) : Prop :=
  ∀ v ∈ U, ∀ x ∈ S, x ∉ U → x ∈ vicinity 8 v → x ∈ F

private theorem finish {o : Site} {S U : Finset Site} (hs : Rooted o S) (ho : o ∈ U)
    (hu : U ⊆ Insert.insert o S) (hf : Ready (Insert.insert o S) U ∅) : Insert.insert o S = U := by
  refine Finset.Subset.antisymm ?_ hu
  rcases hs.touch U ho with h | ⟨v,hv,x,hx,hxu,hxv⟩
  · exact h
  · exact False.elim (Finset.notMem_empty x (hf _ hv _ hx hxu hxv))

theorem finite_degree : ∃ d : ℕ, ∀ x, (vicinity 8 x).card ≤ d :=
  ⟨(box 8).card,card_vicinity 8⟩

/-- A uniform degree bound, kept symbolic when evaluating the queue length. -/
def degree : ℕ := finite_degree.choose

theorem degree_bound (x : Site) : (vicinity 8 x).card ≤ degree :=
  finite_degree.choose_spec x

private theorem mem_scan {o : Site} {S : Finset Site} (hs : Rooted o S) (n : ℕ)
    (U F : Finset Site) (ho : o ∈ U) (hu : U ⊆ Insert.insert o S)
    (hr : Ready (Insert.insert o S) U F)
    (hb : F.card + degree * (Insert.insert o S).card ≤ n + degree * U.card) :
    Insert.insert o S ∈ scan n U F := by
  induction n generalizing U F with
  | zero =>
    have ha := Nat.mul_le_mul_left degree (Finset.card_le_card hu)
    have he : F = ∅ := Finset.card_eq_zero.mp (by omega)
    subst F
    exact Finset.mem_singleton.mpr (finish hs ho hu hr)
  | succ n ih =>
    rw [scan]
    split
    next h =>
      let x := h.choose
      have hx : x ∈ F := h.choose_spec
      have hcard := Finset.card_erase_add_one hx
      apply Finset.mem_union.mpr
      by_cases hv : x ∈ Insert.insert o S ∧ x ∉ U
      · right
        refine ih (insert x U) (F.erase x ∪ vicinity 8 x) (Finset.mem_insert_of_mem ho)
          (Finset.insert_subset_iff.mpr ⟨hv.1,hu⟩) ?_ ?_
        · intro v hh y hy hne hyv
          obtain ⟨hm,hnu⟩ := not_or.mp (Finset.mem_insert.not.mp hne)
          rcases Finset.mem_insert.mp hh with rfl | hv'
          · exact Finset.mem_union_right _ hyv
          · exact Finset.mem_union_left _
              (Finset.mem_erase.mpr ⟨hm,hr v hv' y hy hnu hyv⟩)
        · have hd := degree_bound x
          have hf := Finset.card_union_le (F.erase x) (vicinity 8 x)
          rw [Finset.card_insert_of_notMem hv.2, Nat.mul_add, Nat.mul_one]
          omega
      · left
        refine ih U (F.erase x) ho hu ?_ (by omega)
        intro v hv' y hy hy' hyv
        exact Finset.mem_erase.mpr ⟨fun he => hv (he ▸ And.intro hy hy'),
          hr v hv' y hy hy' hyv⟩
    next h =>
      have he := Finset.not_nonempty_iff_eq_empty.mp h
      subst F
      exact Finset.mem_singleton.mpr (finish hs ho hu hr)

def animals (o : Site) (n : ℕ) : Finset (Finset Site) :=
  (scan (degree * (n+1)) {o} (vicinity 8 o)).filter fun S => S.card ≤ n+1

theorem animals_card (o : Site) (n : ℕ) : (animals o n).card ≤ 2^(degree * (n+1)) :=
  (Finset.card_filter_le _ _).trans (card_scan _ _ _)

theorem member_size {o : Site} {n : ℕ} {U : Finset Site} (hu : U ∈ animals o n) :
    U.card ≤ n+1 := by
  unfold animals at hu
  exact (Finset.mem_filter.mp hu).2

theorem Rooted.member {o : Site} {n : ℕ} {S : Finset Site} (hs : Rooted o S)
    (hn : S.card ≤ n) : Insert.insert o S ∈ animals o n := by
  have he : (Insert.insert o S).card ≤ n+1 := (Finset.card_insert_le _ _).trans (by omega)
  unfold animals
  refine Finset.mem_filter.mpr ⟨mem_scan hs (degree * (n+1)) {o} (vicinity 8 o)
    (Finset.mem_singleton_self _) (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    ?_ ?_, he⟩
  · intro v hv y _ _ hyv
    rwa [Finset.mem_singleton.mp hv] at hyv
  · have hd := degree_bound o
    rw [Finset.card_singleton,Nat.mul_one,add_comm (degree * (n+1))]
    exact Nat.add_le_add hd (Nat.mul_le_mul_left _ he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Animal
end
