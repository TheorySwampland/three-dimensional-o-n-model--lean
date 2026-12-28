module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelMatching
import Mathlib.Data.Fintype.CardEmbedding

/-! Splitting a prescribed list of local segments into equal-sign
external legs. Distinguishing both ends of each segment keeps the
bijection exact before averaging over orientations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair

open StatisticalMechanics.PhaseDiagram.XY.Current.Label
open scoped Classical

variable {H J : Type}

abbrev Cut (H : Type) (τ : Pairing J) :=
  {z : Pairing H × (J ↪ H) // ∀ j, z.1.val (z.2 j) = z.2 (τ.val j)}

variable {τ : Pairing J} {a : H → Bool} {b : Bool}

def fits (a : H → Bool) (b : Bool) (z : Cut H τ) : Prop :=
  (∀ j, a (z.val.2 j) = !b) ∧ ∀ x ∉ Set.range z.val.2, a (z.val.1.val x) = !(a x)

abbrev Chosen (τ : Pairing J) (a : H → Bool) (b : Bool) :=
  {z : Cut H τ // fits a b z}

def extend (a : H → Bool) (b : Bool) : H ⊕ J → Bool := Sum.elim a (fun _ => b)

namespace Choose

variable (z : Chosen τ a b)

def cut : H ⊕ J → H ⊕ J
  | .inr j => .inl (z.val.val.2 j)
  | .inl x => if h : x ∈ Set.range z.val.val.2 then .inr h.choose
    else .inl (z.val.val.1.val x)

theorem cut_tag (j : J) : cut z (.inl (z.val.val.2 j)) = .inr j := by
  rw [cut,dite_eq_left (Set.mem_range_self j)]
  exact congrArg Sum.inr (z.val.val.2.injective (Set.mem_range_self j).choose_spec)

theorem cut_other {x : H} (hx : x ∉ Set.range z.val.val.2) :
    cut z (.inl x) = .inl (z.val.val.1.val x) := by rw [cut,dite_eq_right hx]

theorem other {x : H} (hx : x ∉ Set.range z.val.val.2) :
    z.val.val.1.val x ∉ Set.range z.val.val.2 := by
  rintro ⟨j,hj⟩
  apply hx
  refine ⟨τ.val j,?_⟩
  rw [← z.val.property,hj,z.val.val.1.property.1]

theorem involutive : Function.Involutive (cut z) := by
  rintro (x|j)
  · by_cases h : x ∈ Set.range z.val.val.2
    · obtain ⟨j,rfl⟩ := h
      rw [cut_tag]; rfl
    rw [cut_other z h,cut_other z (other z h),z.val.val.1.property.1]
  exact cut_tag z j

theorem opposite (x : H ⊕ J) : extend a b (cut z x) = !(extend a b x) := by
  cases x with
  | inr j => exact z.property.1 j
  | inl x =>
    by_cases h : x ∈ Set.range z.val.val.2
    · obtain ⟨j,rfl⟩ := h
      rw [cut_tag]
      change b = !(a _)
      rw [z.property.1,Bool.not_not]
    rw [cut_other z h]
    exact z.property.2 x h

def matching : Matching (extend a b : H ⊕ J → Bool) := by
  refine ⟨⟨cut z,involutive z,?_⟩,opposite z⟩
  intro x hx
  have ht := opposite z x
  rw [hx] at ht
  cases he : extend a b x <;> simp [he] at ht

end Choose

namespace Join

variable (τ : Pairing J) (M : Matching (extend a b : H ⊕ J → Bool))

theorem has_end (j : J) : ∃ x : H, M.val.val (.inr j) = .inl x := by
  cases h : M.val.val (.inr j) with
  | inl x => exact ⟨x,rfl⟩
  | inr i =>
    have ht := M.property (.inr j)
    rw [h] at ht
    change b = !b at ht
    cases b <;> contradiction

def port : J ↪ H where
  toFun j := (has_end M j).choose
  inj' i j h := by
    have he : M.val.val (.inr i) = M.val.val (.inr j) := by
      rw [(has_end M i).choose_spec,(has_end M j).choose_spec]
      exact congrArg Sum.inl h
    exact Sum.inr.inj ((pairingPerm M.val).injective he)

theorem hit (j : J) : M.val.val (.inr j) = .inl (port M j) := (has_end M j).choose_spec

theorem back (j : J) : M.val.val (.inl (port M j)) = .inr j := by
  rw [← hit,M.val.property.1]

def join (x : H) : H :=
  match M.val.val (.inl x) with
  | .inl y => y
  | .inr j => port M (τ.val j)

theorem join_port (j : J) : join τ M (port M j) = port M (τ.val j) := by
  simp only [join,back]

theorem other {x : H} (hx : x ∉ Set.range (port M)) :
    M.val.val (.inl x) = .inl (join τ M x) := by
  unfold join
  cases h : M.val.val (.inl x) with
  | inl y => rfl
  | inr j =>
    apply False.elim (hx ⟨j,?_⟩)
    exact Sum.inl.inj (show (Sum.inl (port M j) : H ⊕ J) = .inl x by
      rw [← hit,← h,M.val.property.1])

theorem involutive : Function.Involutive (join τ M) := by
  intro x
  by_cases hx : x ∈ Set.range (port M)
  · obtain ⟨j,rfl⟩ := hx
    rw [join_port,join_port,τ.property.1]
  have h : M.val.val (.inl (join τ M x)) = .inl x := by
    rw [← other τ M hx,M.val.property.1]
  rw [join,h]

theorem no_fixed (x : H) : join τ M x ≠ x := by
  by_cases hx : x ∈ Set.range (port M)
  · obtain ⟨j,rfl⟩ := hx
    rw [join_port]
    exact (port M).injective.ne (τ.property.2 j)
  intro he
  exact M.val.property.2 _ ((other τ M hx).trans (congrArg Sum.inl he))

def chosen : Chosen τ a b := by
  refine ⟨⟨(⟨join τ M,involutive τ M,no_fixed τ M⟩,port M),join_port τ M⟩,?_,?_⟩
  · intro j
    have ht := M.property (.inr j)
    rw [hit] at ht
    exact ht
  intro x hx
  have ht := M.property (.inl x)
  rw [other τ M hx] at ht
  exact ht

end Join

theorem port_matching (z : Chosen τ a b) : Join.port (Choose.matching z) = z.val.val.2 := by
  ext j
  exact Sum.inl.inj (Join.hit (Choose.matching z) j).symm

theorem chosen_matching (z : Chosen τ a b) :
    Join.chosen τ (Choose.matching z) = z := by
  refine Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext (funext fun x => ?_)) (port_matching z)))
  change Join.join τ (Choose.matching z) x = z.val.val.1.val x
  by_cases hx : x ∈ Set.range z.val.val.2
  · obtain ⟨j,rfl⟩ := hx
    rw [z.val.property,← port_matching z,Join.join_port]
  have hx' : x ∉ Set.range (Join.port (Choose.matching z)) := by rwa [port_matching]
  exact Sum.inl.inj ((Join.other τ (Choose.matching z) hx').symm.trans
    (Choose.cut_other z hx))

theorem matching_chosen (τ : Pairing J) (M : Matching (extend a b : H ⊕ J → Bool)) :
    Choose.matching (Join.chosen τ M) = M := by
  refine Subtype.ext (Subtype.ext (funext fun x => ?_))
  change Choose.cut (Join.chosen τ M) x = M.val.val x
  cases x with
  | inr j => exact (Join.hit M j).symm
  | inl x =>
    by_cases hx : x ∈ Set.range (Join.port M)
    · obtain ⟨j,rfl⟩ := hx
      exact (Choose.cut_tag (Join.chosen τ M) j).trans (Join.back M j).symm
    exact (Choose.cut_other (Join.chosen τ M) hx).trans (Join.other τ M hx).symm

def localEquiv (τ : Pairing J) (a : H → Bool) (b : Bool) :
    Chosen τ a b ≃ Matching (extend a b : H ⊕ J → Bool) where
  toFun := Choose.matching
  invFun := Join.chosen τ
  left_inv := chosen_matching
  right_inv := matching_chosen τ

variable [Fintype H] [Fintype J] [DecidableEq H] [DecidableEq J]

theorem card_chosen (τ : Pairing J) (a : H → Bool) (b : Bool) :
    Fintype.card (Chosen τ a b) =
      if Balanced (extend a b : H ⊕ J → Bool)
      then ((Fintype.card H + Fintype.card J) / 2).factorial else 0 := by
  rw [Fintype.card_congr (localEquiv τ a b)]
  split
  · next h =>
    rw [card_matching h,Fintype.card_sum]
  · next h =>
    exact Fintype.card_eq_zero_iff.mpr
      ⟨fun M => h (balanced_of_compatible M.property)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair
end
