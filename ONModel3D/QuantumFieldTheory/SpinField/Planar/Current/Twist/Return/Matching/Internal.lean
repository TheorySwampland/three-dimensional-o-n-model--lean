module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Diagram

/-! In a marked pairing, restore the external ports before deleting
a prescribed collection of matched pairs. What remains is a matching
on the complementary set of half-edges and all the ports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching

open StatisticalMechanics PhaseDiagram XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open Current.Field.Pair
open Current.Field.Pair.Tape (Half Copy At Bits place pointing accepts copies)
open scoped Classical

variable {H : Type} {a : H → Bool} {s : H → Prop}

def restrict (P : XY.Current.Label.Matching a)
    (h : ∀ x, s x → s (P.val.val x)) :
    XY.Current.Label.Matching (fun x : {x // ¬s x} => a x) := by
  let f (x : {x // ¬s x}) : {x // ¬s x} :=
    ⟨P.val.val x,fun hs => x.property ((P.val.property.1 x.val) ▸ h _ hs)⟩
  exact ⟨⟨f,fun x => Subtype.ext (P.val.property.1 x),fun x he =>
    P.val.property.2 x (congrArg Subtype.val he)⟩,fun x => P.property x⟩

theorem restrict_unique (P Q : XY.Current.Label.Matching a)
    (hp : ∀ x, s x → s (P.val.val x)) (hq : ∀ x, s x → s (Q.val.val x))
    (he : ∀ x, s x → P.val.val x = Q.val.val x)
    (hr : restrict P hp = restrict Q hq) : P = Q := by
  refine Subtype.ext (Subtype.ext (funext fun x => ?_))
  by_cases hx : s x
  · exact he x hx
  exact congrArg (fun M : XY.Current.Label.Matching (fun x : {x // ¬s x} => a x) =>
    (M.val.val ⟨x,hx⟩).val) hr

variable {I T : Type} [Fintype I] [Fintype T]
  {J : I → Type} [∀ i, Fintype (J i)] {c : ∀ i, J i → Bool}

theorem forced (S : ∀ i, J i → Prop) (P : ∀ i, T → XY.Current.Label.Matching (c i))
    (hinj : Function.Injective fun t i => P i t)
    (hs : ∀ i t x, S i x → S i ((P i t).val.val x))
    (he : ∀ i t u x, S i x → (P i t).val.val x = (P i u).val.val x) :
    Fintype.card T ≤ ∏ i, (Fintype.card {x // ¬S i x} / 2).factorial := by
  let f (t : T) (i : I) := restrict (P i t) (hs i t)
  have hf : Function.Injective f := fun t u e =>
    hinj (funext fun i => restrict_unique _ _ _ _ (he i t u) (congrFun e i))
  rcases isEmpty_or_nonempty T with h|⟨⟨t⟩⟩
  · rw [Fintype.card_eq_zero_iff.mpr h]
    exact Nat.zero_le _
  refine (Fintype.card_le_of_injective f hf).trans_eq ?_
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ =>
    card_matching (balanced_of_compatible (f t i).property)

variable {k : ℕ} {b : Bool}

abbrev Marked (H : Type) (k : ℕ) := Σ p : Pairing H, Position p k

abbrev Valid (k : ℕ) (a : H → Bool) (b : Bool) :=
  Σ p : Pairing H, {e : Position p k // respects a b p e}

def openPorts (k : ℕ) (a : H → Bool) (b : Bool) :
    Valid k a b ≃ XY.Current.Label.Matching (extend a b : H ⊕ Tag k → Bool) :=
  (Current.Field.Pair.split k a b).symm.trans (localEquiv (reverse k) a b)

theorem preserves {p : Pairing H} {e : Position p k} (h : respects a b p e)
    {x : H} (hx : x ∉ Set.range e.val) :
    (openPorts k a b ⟨p,e,h⟩).val.val (.inl x) = .inl (p.val x) :=
  Choose.cut_other ((Current.Field.Pair.split k a b).symm ⟨p,e,h⟩) hx

def inside (k : ℕ) (s : H → Prop) : H ⊕ Tag k → Prop := Sum.elim s (fun _ => False)

theorem card_remaining [Fintype H] (k : ℕ) (s : H → Prop) :
    Fintype.card {x // ¬inside k s x} = Fintype.card {x // ¬s x} + 2*k := by
  simp only [Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter,
    Fintype.sum_sum_type]
  simp [inside,Tag,mul_comm]
  exact Finset.sum_congr rfl fun x _ => by by_cases h : s x <;> simp [h]

omit [Fintype I] [∀ i, Fintype (J i)] in
private theorem marks_eq {K : I → ℕ} {p q : Stitch J} {e : Marks J p K} {f : Marks J q K}
    (h : ∀ i, (⟨p i,e i⟩ : Marked (J i) (K i)) = ⟨q i,f i⟩) :
    (⟨p,e⟩ : Σ p : Stitch J, Marks J p K) = ⟨q,f⟩ := by
  have hp : p = q := funext fun i => congrArg Sigma.fst (h i)
  subst q
  have he : e = f := funext fun i => (Sigma.mk.inj (h i)).2.eq
  rw [he]

theorem ports (S : ∀ i, J i → Prop) (K : I → ℕ) (b : I → Bool)
    (P : T → Stitch J) (e : ∀ t, Marks J (P t) K)
    (hl : ∀ t, legal J K c b (P t) (e t))
    (hinj : Function.Injective fun t => (⟨P t,e t⟩ : Σ p : Stitch J, Marks J p K))
    (hu : ∀ t i x, S i x → x ∉ Set.range (e t i).val)
    (hs : ∀ t i x, S i x → S i ((P t i).val x))
    (he : ∀ t u i x, S i x → (P t i).val x = (P u i).val x) :
    Fintype.card T ≤ ∏ i, (Fintype.card {x // ¬S i x} / 2 + K i).factorial := by
  let f (i : I) (t : T) := openPorts (K i) (c i) (b i) ⟨P t i,e t i,hl t i⟩
  have hi : Function.Injective fun t i => f i t := by
    intro t u ht
    refine hinj (marks_eq fun i => ?_)
    have hh := (openPorts (K i) (c i) (b i)).injective (congrFun ht i)
    exact congrArg (fun z : Valid (K i) (c i) (b i) =>
      (⟨z.1,z.2.val⟩ : Marked (J i) (K i))) hh
  have h1 (i : I) (t : T) (x) (hx : inside (K i) (S i) x) :
      inside (K i) (S i) ((f i t).val.val x) := by
    cases x with
    | inl x =>
      rw [show (f i t).val.val (.inl x) = .inl ((P t i).val x) from
        preserves (hl t i) (hu t i x hx)]
      exact hs t i x hx
    | inr j => exact False.elim hx
  have h2 (i : I) (t u : T) (x) (hx : inside (K i) (S i) x) :
      (f i t).val.val x = (f i u).val.val x := by
    cases x with
    | inl x =>
      exact (preserves (hl t i) (hu t i x hx)).trans
        ((congrArg Sum.inl (he t u i x hx)).trans (preserves (hl u i) (hu u i x hx)).symm)
    | inr j => exact False.elim hx
  refine (forced _ f hi h1 h2).trans_eq (Finset.prod_congr rfl fun i _ => ?_)
  rw [card_remaining]
  congr 1
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching
end

/-! The root slot is either empty or belongs to a closed component
without marked pairs. Orienting the component selects exactly one
outgoing half-edge of each such pair. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching

open StatisticalMechanics PhaseDiagram XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open Current.Field.Pair
open Current.Field.Pair.Tape (Half Copy At Bits place pointing accepts copies)
open scoped Classical

open Current.Field.Pair.Tape (diagram stitch_at stitch other orient orient_other)
set_option synthInstance.maxSize 1024

variable {V E : Type} {R : Rotor V E} {m : E ⊕ V → ℕ}
  {P : Stitch (At R m)} {K : V → ℕ} (e : Marks (At R m) P K)

def clear (h : Half m) : Prop :=
  ∀ (x : V) (t : At R m x), t.val = h → t ∉ Set.range (e x).val

def internal (h : Half m) : Prop :=
  ∀ w, (diagram P).piece w = (diagram P).piece h → place R w ≠ none ∧ clear e w

theorem internal_of_piece {h w : Half m} (hc : internal e h)
    (hw : (diagram P).piece w = (diagram P).piece h) : internal e w :=
  fun t ht => hc t (ht.trans hw)

theorem internal_other {h : Half m} (hc : internal e h) : internal e (other h) :=
  internal_of_piece e hc ((diagram P).piece_rev h)

theorem internal_partner {x : V} {t : At R m x} (hc : internal e t.val) :
    internal e ((P x).val t).val := by
  rw [← stitch_at]
  exact internal_of_piece e hc ((diagram P).piece_pair _)

abbrev Slots (i : V) := {t : At R m i // internal e t.val}

def slotPair (i : V) : Pairing (Slots e i) := by
  let f (t : Slots e i) : Slots e i := ⟨(P i).val t.val,internal_partner e t.property⟩
  exact ⟨f,fun t => Subtype.ext ((P i).property.1 t.val),
    fun t ht => (P i).property.2 t.val (congrArg Subtype.val ht)⟩

variable {a : Bits m}

theorem slot_compatible (i : V) (hl : legal (At R m) K (pointing R a) (fun _ => true) P e) :
    Compatible (fun t : Slots e i => pointing R a i t.val) (slotPair e i) :=
  fun t => (hl i).2 t.val ((t.property _ rfl).2 i _ rfl)

theorem orient_stitch (hl : legal (At R m) K (pointing R a) (fun _ => true) P e)
    {h : Half m} (hc : internal e h) : orient a (stitch P h) = !(orient a h) := by
  obtain ⟨x,hx⟩ : ∃ x, place R h = some x := by
    cases hy : place R h with
    | none => exact False.elim ((hc h rfl).1 hy)
    | some x => exact ⟨x,rfl⟩
  let t : At R m x := ⟨h,hx⟩
  change orient a (stitch P t.val) = _
  rw [stitch_at]
  exact (hl x).2 t ((hc h rfl).2 x t rfl)

theorem orient_step (hl : legal (At R m) K (pointing R a) (fun _ => true) P e)
    {h : Half m} (hc : internal e h) : orient a ((diagram P).step h) = orient a h := by
  change orient a (stitch P (other h)) = _
  rw [orient_stitch e hl (internal_other e hc),orient_other,Bool.not_not]


abbrev Out (a : Bits m) (i : V) :=
  Outgoing (fun t : Slots e i => pointing R a i t.val)

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem slots_eq (i : V) (hl : legal (At R m) K (pointing R a) (fun _ => true) P e) :
    Fintype.card (Slots e i) = 2 * Fintype.card (Out e a i) := by
  let w (t : Slots e i) := pointing R a i t.val
  have hu : Fintype.card (Incoming w) = Fintype.card (Outgoing w) :=
    balanced_of_compatible (slot_compatible e i hl)
  rw [← card_in_out w,hu,two_mul]

def leftover (i : V) : ℝ :=
  (1 + (Fintype.card (Slots e i) : ℝ) / 2) /
    ((Fintype.card (At R m i) / 2 + K i : ℕ) + 1 : ℝ)

theorem leftover_eq (i : V) (hl : legal (At R m) K (pointing R a) (fun _ => true) P e) :
    leftover e i =
      Fintype.card (Option (Out e a i)) / ((Fintype.card (At R m i) / 2 + K i : ℕ) + 1 : ℝ) := by
  rw [leftover,slots_eq e i hl,Fintype.card_option]
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching
end
