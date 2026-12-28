module

import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-! Balanced alternating marks. Record both incidences and both orders
of a pair of marked visits. A set on which these data are constant
admits the alternating signs in the selected order, even when two
successive visits concern the same pair of strands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap

variable {I C Γ : Type} {m : ℕ}

private theorem fan (C : Type) [Fintype C] [Nonempty C] (n : ℕ) :
    ∃ p : ℕ, ∀ (I : Type) (f : I → I → C) (s : Finset I), p ≤ s.card →
      ∃ x : Fin n → I, Function.Injective x ∧ (∀ i, x i ∈ s) ∧
      ∃ c : Fin n → C, ∀ i j, i < j → f (x i) (x j) = c i := by
  classical
  induction n with
  | zero =>
    exact ⟨0,fun _ _ _ _ => ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      Fin.elim0,fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨Fintype.card C * p + 1,fun I f s hs => ?_⟩
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    have ht : (Finset.univ : Finset C).card * p ≤ (s.erase a).card := by
      rw [Finset.card_univ,Finset.card_erase_of_mem ha]
      omega
    obtain ⟨b,_,hb⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (f := f a) (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty ht
    obtain ⟨x,hx,hi,c,hc⟩ := hp I f _ hb
    have hy (i : Fin n) : x i ≠ a ∧ x i ∈ s :=
      Finset.mem_erase.mp (Finset.mem_filter.mp (hi i)).1
    refine ⟨Fin.cons a x,Fin.cons_injective_of_injective ?_ hx,?_,Fin.cons b c,?_⟩
    · rintro ⟨i,he⟩
      exact (hy i).1 he
    · intro i
      cases i using Fin.cases with
      | zero => exact ha
      | succ i => simpa using (hy i).2
    · intro i j hij
      cases j using Fin.cases with
      | zero => exact ((Fin.zero_le i).not_gt hij).elim
      | succ j =>
        cases i using Fin.cases with
        | zero => simpa using (Finset.mem_filter.mp (hi j)).2
        | succ i => simpa using hc i j (Fin.succ_lt_succ_iff.mp hij)

theorem homogeneous (C : Type) [Fintype C] [Nonempty C] (m : ℕ) :
    ∃ p : ℕ, m ≤ p ∧ ∀ f : Fin p → Fin p → C, ∃ x : Fin m ↪ Fin p,
      ∃ c : C, ∀ i j, i < j → f (x i) (x j) = c := by
  classical
  obtain ⟨p,hp⟩ := fan C (Fintype.card C * m)
  refine ⟨max p m,le_max_right ..,fun f => ?_⟩
  obtain ⟨x,hx,_,g,hg⟩ := hp _ f Finset.univ (by
    rw [Finset.card_univ,Fintype.card_fin]; exact le_max_left ..)
  obtain ⟨c,_,hc⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := Finset.univ) (t := Finset.univ) (n := m) (f := g)
    (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty (by simp)
  obtain ⟨s,hs,hc'⟩ := Finset.exists_subset_card_eq hc
  let y := s.orderEmbOfFin hc'
  exact ⟨⟨x ∘ y,hx.comp y.injective⟩,c,fun i j hij =>
    (hg _ _ (y.strictMono hij)).trans
      (Finset.mem_filter.mp (hs (s.orderEmbOfFin_mem hc' i))).2⟩

/-- A marked meeting chooses a segment on each of two distinct open
strands. The rank is the segment position on its own strand. -/
structure Mark (Γ : Type) where
  strand : Bool ↪ Γ
  rank : Bool → ℕ

/-- Two visits to a common strand with the same sign have an
intermediate visit on that strand. Equal ranks are allowed here,
as they can occur in sampling with replacement. -/
def alternating (x : Fin m → Mark Γ) : Prop :=
  ∀ i j, i < j → i.val % 2 = j.val % 2 →
    ∀ a b, (x i).strand a = (x j).strand b →
      ∃ k, i < k ∧ k < j ∧ ∃ c, (x k).strand c = (x i).strand a ∧
        ((x i).rank a ≤ (x k).rank c ∧ (x k).rank c ≤ (x j).rank b ∨
         (x j).rank b ≤ (x k).rank c ∧ (x k).rank c ≤ (x i).rank a)

private abbrev Color := Bool → Bool → Bool × Bool

private def comparison (x y : Mark Γ) : Color := by
  classical
  exact fun a b => (decide (x.strand a = y.strand b), decide (x.rank a ≤ y.rank b))

private theorem alternating_of_fixed {x : Fin m → Mark Γ} {c : Color}
    (hc : ∀ i j, i < j → comparison (x i) (x j) = c) :
    alternating x := by
  intro i j hij he a b hab
  let k : Fin m := ⟨i.val+1,by omega⟩
  have hik : i < k := show i.val < i.val + 1 from Nat.lt_succ_self _
  have hkj : k < j := show i.val + 1 < j.val from by omega
  have h₁ := congrFun (congrFun ((hc i k hik).trans (hc i j hij).symm) a) b
  have h₂ := congrFun (congrFun ((hc k j hkj).trans (hc i j hij).symm) a) b
  have he₁ : (x i).strand a = (x k).strand b := by
    simpa [comparison,hab] using congrArg Prod.fst h₁
  have he₂ : (x k).strand a = (x j).strand b := by
    simpa [comparison,hab] using congrArg Prod.fst h₂
  have h : a = b := (x k).strand.injective ((he₂.trans hab.symm).trans he₁)
  subst b
  refine ⟨k,hik,hkj,a,he₁.symm,?_⟩
  have hm : ((x i).rank a ≤ (x k).rank a) ↔ ((x k).rank a ≤ (x j).rank a) := by
    simpa [comparison] using congrArg Prod.snd (h₁.trans h₂.symm)
  omega

theorem extraction (m : ℕ) :
    ∃ p : ℕ, m ≤ p ∧ ∀ (Γ : Type) (x : Fin p → Mark Γ),
      ∃ e : Fin m ↪ Fin p, alternating (x ∘ e) := by
  obtain ⟨p,hp,hc⟩ := homogeneous Color m
  refine ⟨p,hp,fun Γ x => ?_⟩
  obtain ⟨e,c,he⟩ := hc (fun i j => comparison (x i) (x j))
  exact ⟨e,alternating_of_fixed (c := c) he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap
end
