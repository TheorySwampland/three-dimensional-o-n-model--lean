module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Site

/-! A single insertion records one ordered end of an ordinary pair.
Its charge ratio counts the incident half-edges lying on open strands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Slot

open StatisticalMechanics PhaseDiagram XY.Current.Label
open Susceptibility.Average (Rotor)
open Current.Field.Pair
open Current.Field.Pair.Tape (At Draw diagram LabelIndex seen resize)
open Current.Field.Pair.Trace (openPiece)
open scoped Classical
set_option synthInstance.maxSize 1024

variable {H : Type} (p : Pairing H)

def orient (u : H) : Position p 1 := by
  let f (j : Tag 1) := if j.2 then p.val u else u
  refine ⟨⟨f,?_⟩,?_⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ he
    refine Prod.ext (Subsingleton.elim a c) ?_
    cases b <;> cases d
    · rfl
    · exact ((p.property.2 u) he.symm).elim
    · exact ((p.property.2 u) he).elim
    · rfl
  · rintro ⟨a,b⟩
    cases b <;> simp [f,reverse,p.property.1]

theorem orient_equiv (u : Position p 1) : orient p (u.val (0,false)) = u := by
  refine Subtype.ext (Function.Embedding.ext ?_)
  rintro ⟨j,b⟩
  obtain rfl : j = 0 := Subsingleton.elim _ _
  cases b
  · rfl
  · exact u.property (0,false)

theorem resize_cancel {r k : ℕ} (h : r = k) (u : Position p r) :
    resize h (resize h.symm u) = u := by
  subst k
  rfl

theorem resize_eval {r k : ℕ} (h : r = k) (u : Position p k) (j : Fin r) (s : Bool) :
    (resize h u).val (j,s) = u.val (Fin.cast h j,s) := by
  subst k
  rfl

variable {V E : Type} [DecidableEq V] {R : Rotor V E} {n : E ⊕ V → ℕ}
  (P : Stitch (At R n)) (k : V → ℕ) (i : V)

theorem at_eq (hi : k i = 0) : (k + Pi.single i 1 : V → ℕ) i = 1 := by simp [hi]

theorem away {x : V} (hx : x ≠ i) : (k + Pi.single i 1 : V → ℕ) x = k x := by simp [hx]

def omitAt (hi : k i = 0) (e : Marks (At R n) P (k + Pi.single i 1)) :
    Marks (At R n) P k :=
  fun x => if hx : x = i then resize (hx ▸ hi : k x = 0) (Tape.emptyPosition (P x))
    else resize (away k i hx).symm (e x)

def headAt (hi : k i = 0) (e : Marks (At R n) P (k + Pi.single i 1)) :=
  (resize (at_eq k i hi).symm (e i)).val (0,false)

def attach (hi : k i = 0) (e : Marks (At R n) P k) (t : At R n i) :
    Marks (At R n) P (k + Pi.single i 1) :=
  fun x => if hx : x = i then
    resize (by rw [hx,at_eq k i hi] : (k + Pi.single i 1 : V → ℕ) x = 1)
      (orient (P x) (hx.symm ▸ t))
    else resize (away k i hx) (e x)

theorem attach_at (hi : k i = 0) (e : Marks (At R n) P k) (t : At R n i) :
    attach P k i hi e t i = resize (at_eq k i hi) (orient (P i) t) := by
  rw [attach,dite_eq_left rfl]

theorem attach_away (hi : k i = 0) (e : Marks (At R n) P k) (t : At R n i)
    {x : V} (hx : x ≠ i) :
    attach P k i hi e t x = resize (away k i hx) (e x) := by
  rw [attach,dite_eq_right hx]

def merge (hi : k i = 0) :
    Marks (At R n) P (k + Pi.single i 1) ≃ Marks (At R n) P k × At R n i where
  toFun e := (omitAt P k i hi e,headAt P k i hi e)
  invFun u := attach P k i hi u.1 u.2
  left_inv e := by
    funext x
    change attach P k i hi (omitAt P k i hi e) (headAt P k i hi e) x = e x
    by_cases hx : x = i
    · subst x
      rw [attach_at,headAt,orient_equiv,resize_cancel]
    rw [attach_away _ _ _ _ _ _ hx,omitAt,dite_eq_right hx,resize_cancel]
  right_inv u := by
    refine Prod.ext ?_ ?_
    · funext x
      by_cases hx : x = i
      · subst x
        refine Subtype.ext (Function.Embedding.ext fun j => ?_)
        exact False.elim (Nat.not_lt_zero _ (j.1.isLt.trans_eq hi))
      change omitAt P k i hi (attach P k i hi u.1 u.2) x = u.1 x
      rw [omitAt,dite_eq_right hx,attach_away _ _ _ _ _ _ hx,resize_cancel]
    change headAt P k i hi (attach P k i hi u.1 u.2) = u.2
    rw [headAt,attach_at,resize_cancel]
    rfl

def index (i : V) : LabelIndex (Pi.single i 1) :=
  ⟨i,⟨0,by simp⟩⟩

theorem unique (i : V) (j : LabelIndex (Pi.single i 1)) : j = index i := by
  obtain ⟨x,j⟩ := j
  have hj : j.val < (Pi.single i 1 : V → ℕ) x := j.isLt
  by_cases hx : x = i
  · subst x
    simp only [Pi.single_eq_same] at hj
    refine congrArg (Sigma.mk (β := fun x => Fin ((Pi.single i 1 : V → ℕ) x)) i) ?_
    exact Fin.ext (show j.val = 0 by omega)
  simp [hx] at hj

def select : Marks (At R n) P (Pi.single i 1) ≃ At R n i := by
  let f (e : Marks (At R n) P (Pi.single i 1)) :=
    (e i).val ((index i).2,false)
  have he (e : Marks (At R n) P (Pi.single i 1)) :
      f e = (resize (show (Pi.single i 1 : V → ℕ) i = 1 by simp).symm (e i)).val (0,false) := by
    rw [resize_eval]
    rfl
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro e u h
    funext x
    by_cases hx : x = i
    · subst x
      rw [he,he] at h
      apply Tape.resize_inj (show (Pi.single i 1 : V → ℕ) i = 1 by simp).symm
      exact (orient_equiv _ _).symm.trans ((congrArg (orient (P i)) h).trans
        (orient_equiv _ _))
    refine Subtype.ext (Function.Embedding.ext fun j => ?_)
    have hz : j.1.val < (Pi.single i 1 : V → ℕ) x := j.1.isLt
    simp [hx] at hz
  · intro t
    let e : Marks (At R n) P (Pi.single i 1) :=
      fun x => if hx : x = i then resize (by simp [hx])
        (orient (P x) (hx.symm ▸ t)) else resize (by simp [hx]) (Tape.emptyPosition (P x))
    refine ⟨e,?_⟩
    rw [he,show e i = resize (by simp) (orient (P i) t) from dite_eq_left rfl,
      resize_cancel]
    rfl

abbrev OpenAt := {t : At R n i // openPiece (diagram P) ((diagram P).piece t.val)}

theorem distinct_single (e : Marks (At R n) P (Pi.single i 1)) :
    Tape.distinct e ↔ openPiece (diagram P) ((diagram P).piece (select P i e).val) := by
  constructor
  · exact fun h => h.1 (index i)
  · intro h
    refine ⟨fun j => ?_,fun j l _ => (unique i j).trans (unique i l).symm⟩
    rw [unique i j]
    exact h

/-! Preserve the labels of the previous insertion when the new
point lies outside its support, and record the piece of the new label. -/

section Attach

variable (hi : k i = 0)
  (e : Marks (At R n) P k) (t : At R n i)

def fresh (hi : k i = 0) : LabelIndex (k + Pi.single i 1) :=
  ⟨i,⟨0,by simp [hi]⟩⟩

omit [DecidableEq V] in
theorem different (hi : k i = 0) (j : LabelIndex k) : j.1 ≠ i := by
  intro h
  exact Nat.not_lt_zero _ (j.2.isLt.trans_eq ((congrArg k h).trans hi))

def old (hi : k i = 0) (j : LabelIndex k) : LabelIndex (k + Pi.single i 1) :=
  ⟨j.1,Fin.cast (away k i (different k i hi j)).symm j.2⟩

theorem cases_label (j : LabelIndex (k + Pi.single i 1)) :
    j = fresh k i hi ∨ ∃ u, j = old k i hi u := by
  obtain ⟨x,j⟩ := j
  by_cases hx : x = i
  · subst x
    left
    have hj : j.val < 1 := j.isLt.trans_eq (at_eq k i hi)
    refine congrArg (Sigma.mk (β := fun x => Fin ((k + Pi.single i 1 : V → ℕ) x)) i) ?_
    exact Fin.ext (show j.val = 0 by omega)
  exact Or.inr ⟨⟨x,Fin.cast (away k i hx) j⟩,rfl⟩

theorem half_old (j : LabelIndex k) (s : Bool) :
    Tape.half (attach P k i hi e t) (old k i hi j) s = Tape.half e j s := by
  let hx := different k i hi j
  change ((attach P k i hi e t j.1).val (Fin.cast (away k i hx).symm j.2,s)).val = _
  rw [attach_away _ _ _ _ _ _ hx]
  exact congrArg Subtype.val (resize_eval _ (away k i hx) (e j.1)
    (Fin.cast (away k i hx).symm j.2) s)

theorem half_fresh (s : Bool) :
    Tape.half (attach P k i hi e t) (fresh k i hi) s =
      ((orient (P i) t).val (0,s)).val := by
  change ((attach P k i hi e t i).val (Fin.cast (at_eq k i hi).symm 0,s)).val = _
  rw [attach_at]
  exact congrArg Subtype.val (resize_eval _ (at_eq k i hi) (orient (P i) t)
    (Fin.cast (at_eq k i hi).symm 0) s)

theorem seen_old (j : LabelIndex k) :
    seen (attach P k i hi e t) (old k i hi j) = seen e j :=
  congrArg (diagram P).piece (half_old P k i hi e t j false)

theorem seen_fresh :
    seen (attach P k i hi e t) (fresh k i hi) = (diagram P).piece t.val :=
  congrArg (diagram P).piece (half_fresh P k i hi e t false)

variable [Fintype V] [Fintype E]

theorem denominator_attach (hi : k i = 0) (R : Rotor V E) (n : E ⊕ V → ℕ) :
    denominator (At R n) (k + Pi.single i 1) =
      ((Tape.degree (R := R) (n := n) i:ℝ) + 1) * denominator (At R n) k := by
  let g (x : V) := if x = i then ((Tape.degree (R := R) (n := n) i:ℝ)+1) else 1
  have hg : ∏ x, g x = ((Tape.degree (R := R) (n := n) i:ℝ)+1) := by simp [g]
  rw [← hg,denominator,denominator,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  by_cases hx : x = i
  · subst x
    rw [at_eq k i hi,hi]
    simp only [localFactor,g,ite_true,Nat.add_zero,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one,Tape.degree]
  rw [away k i hx]
  simp [g,hx]

theorem reward_attach (b : V → Bool) (f : (Tape.pin b (attach P k i hi e t)).Solution) :
    Tape.reward b (attach P k i hi e t) *
        2 ^ Fintype.card (Tape.pin b (attach P k i hi e t)).Used *
        ((Tape.degree (R := R) (n := n) i:ℝ) + 1) =
      denominator (At R n) 0 / denominator (At R n) k := by
  have hp := Tape.exact_count b _ f
  have hd := denominator_pos (At R n) k
  have hP := Tape.dimension_pos P
  rw [Tape.reward,denominator_attach k i hi,div_mul_eq_mul_div,
    mul_right_comm (Tape.positions ..),hp]
  field_simp

end Attach

variable [Fintype V] [Fintype E]

theorem denominator_single (R : Rotor V E) (n : E ⊕ V → ℕ) :
    denominator (At R n) (Pi.single i 1) =
      ((Tape.degree (R := R) (n := n) i:ℝ) + 1) * denominator (At R n) 0 := by
  simpa only [zero_add] using denominator_attach 0 i rfl R n

theorem reward_single (e : Marks (At R n) P (Pi.single i 1)) (b : V → Bool) :
    Tape.reward b e =
      if openPiece (diagram P) ((diagram P).piece (select P i e).val) then
        1 / (2 * ((Tape.degree (R := R) (n := n) i : ℝ)+1)) else 0 := by
  have ht (j : LabelIndex (Pi.single i 1)) : b j.1 = b i := by
    rw [unique i j]
    rfl
  have he := Tape.count_same e ht
  have hu : ∑ x, (Pi.single i 1 : V → ℕ) x = 1 := by simp
  rw [hu,pow_one,distinct_single] at he
  rw [Tape.reward,denominator_single]
  have hd := denominator_pos (At R n) 0
  have hp := Tape.dimension_pos P
  split
  · rw [ite_eq_left ‹_›] at he
    field_simp
    linarith only [he]
  · rw [ite_eq_right ‹_›,mul_eq_zero] at he
    rw [he.resolve_right (by norm_num),zero_mul,zero_div]

theorem ratio_eq (b : V → Bool) :
    Tape.ratio (Pi.single i 1) b P =
      (Fintype.card (OpenAt P i) : ℝ) /
        (2 * ((Tape.degree (R := R) (n := n) i : ℝ) + 1)) := by
  rw [Tape.ratio_sum]
  let G (t : At R n i) : ℝ :=
    if openPiece (diagram P) ((diagram P).piece t.val) then
      1 / (2 * ((Tape.degree (R := R) (n := n) i : ℝ) + 1)) else 0
  refine Eq.trans (b := ∑ e, G (select P i e))
    (Finset.sum_congr rfl fun e _ => reward_single P i e b) ?_
  rw [Equiv.sum_comp (select P i) G]
  unfold G OpenAt
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Fintype.card_subtype,
    ← mul_div_assoc,mul_one]

theorem ratio_le_one (b : V → Bool) : Tape.ratio (Pi.single i 1) b P ≤ 1 := by
  rw [ratio_eq,div_le_iff₀ (by positivity),one_mul,Tape.degree]
  have ht := Fintype.card_le_of_injective (fun t : OpenAt P i => t.val) Subtype.val_injective
  exact_mod_cast (show Fintype.card (OpenAt P i) ≤
    2 * (Fintype.card (At R n i) / 2 + 1) by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Slot
end
