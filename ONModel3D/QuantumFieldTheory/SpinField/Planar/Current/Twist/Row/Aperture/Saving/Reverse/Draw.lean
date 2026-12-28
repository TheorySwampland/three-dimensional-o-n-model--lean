module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Follow
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Linear

/-! Extract both actual partners of the two active arms. Each
negative label has its own slot, so the split is exact even
when several labels occupy the same vertex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Bridge.Chain.Signed (seen measurable_seen)
open scoped ENNReal


variable {I E : Type}

def get (u : I × I) (i : Bool) : I := if i then u.2 else u.1

def turn (u : I × I) (i : Bool) : I × I := (get u i, get u (!i))

variable [DecidableEq I]

abbrev single (a : I) : I → ℕ := Pi.single a 1

theorem pair_get (u : I × I) (i : Bool) :
    single (get u i) + single (get u (!i)) = pair u := by
  cases i
  · rfl
  exact add_comm (single u.2) (single u.1)

theorem pair_turn (u : I × I) (i : Bool) : pair (turn u i) = pair u := pair_get u i

theorem pair_swap (u : I × I) : pair u.swap = pair u := add_comm (single u.2) (single u.1)

variable [Fintype I]

private def offer (f : I → (I → ℕ) → ℝ≥0∞) (l n : I → ℕ) : ℝ≥0∞ :=
  ∑ a, (l a : ℝ≥0∞) * f a (n - single a)

private theorem offer_add (f : I → (I → ℕ) → ℝ≥0∞) (l m n : I → ℕ) :
    offer f (l+m) n = offer f l n + offer f m n := by
  simp only [offer,Pi.add_apply,Nat.cast_add,add_mul,Finset.sum_add_distrib]

private theorem offer_one (f : I → (I → ℕ) → ℝ≥0∞) (a : I) (n : I → ℕ) :
    offer f (single a) n = f a (n - single a) := by
  rw [offer,Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · simp [single]
  · intro b _ h
    simp [single,h]

private theorem offer_pair (f : I → (I → ℕ) → ℝ≥0∞) (u : I × I) (n : I → ℕ) :
    offer f (pair u) (n + pair u) = ∑ i : Bool, f (get u i) (n + single (get u (!i))) := by
  have ht (i : Bool) : n + pair u - single (get u i) = n + single (get u (!i)) := by
    rw [← pair_get u i,add_comm (single (get u i)),← add_assoc,add_tsub_cancel_right]
  rw [show pair u = single u.1 + single u.2 from rfl,offer_add,offer_one,offer_one,
    Fintype.sum_bool,add_comm]
  exact congrArg₂ (· + ·) (congrArg (f u.2) (ht true)) (congrArg (f u.1) (ht false))

variable [Fintype E] (g : Bridge.Graph I E) {q : I → ℝ}

def route (z u : I × I) (F : Reading I) : Reading I :=
  act (bare g z.1 u.1) (act (bare g z.2 u.2) F)

theorem measurable_route (z u : I × I) {F : Reading I} (hF : Measurable F) :
    Measurable (route g z u F) :=
  measurable_act _ (measurable_act _ hF)

theorem first_four (hq : 0 ≤ q) (x : I) (p : I → ℕ) (w u : I × I) :
    seen g (p + single x) (pair w + pair u) q =
      (∑ i : Bool, act (bare g x (get u i)) (seen g p (pair w + single (get u (!i)))) q) +
       ∑ i : Bool, act (bare g x (get w i)) (seen g p (pair u + single (get w (!i)))) q := by
  let f := fun a n => act (bare g x a) (seen g p n) q
  rw [Signed.follow g hq]
  change offer f (pair w + pair u) (pair w + pair u) = _
  rw [offer_add,offer_pair,add_comm (pair w),offer_pair,add_comm]

theorem first_three (hq : 0 ≤ q) (x : I) (p : I → ℕ) (w : I × I) (u : I) :
    seen g (p + single x) (pair w + single u) q =
      act (bare g x u) (seen g p (pair w)) q +
      ∑ i : Bool, act (bare g x (get w i))
        (seen g p (single u + single (get w (!i)))) q := by
  let f := fun a n => act (bare g x a) (seen g p n) q
  rw [Signed.follow g hq]
  change offer f (pair w + single u) (pair w + single u) = _
  rw [offer_add,offer_one,add_tsub_cancel_right,add_comm (pair w),offer_pair,add_comm]

theorem take_one (hq : 0 ≤ q) (x a : I) (p n : I → ℕ) :
    act (bare g x a) (seen g p n) q ≤ seen g (p + single x) (n + single a) q := by
  let f := fun b m => act (bare g x b) (seen g p m) q
  rw [Signed.follow g hq]
  change _ ≤ offer f (n + single a) (n + single a)
  rw [offer_add,offer_one,add_tsub_cancel_right]
  exact le_add_of_nonneg_left bot_le

theorem split_pair (hq : 0 ≤ q) (z u : I × I) :
    seen g (pair z) (pair u) q = ∑ i : Bool, route g z (turn u i) (Z g) q := by
  have simple (a b : I) {r : I → ℝ} (hr : 0 ≤ r) :
      seen g (single a) (single b) r = act (bare g a b) (Z g) r := by
    rw [← zero_add (single a),Signed.follow g hr]
    change offer (fun y m => act (bare g a y) (seen g 0 m) r) (single b) (single b) = _
    rw [offer_one,tsub_self,Signed.seen_zero]
  rw [show pair z = single z.2 + single z.1 from add_comm _ _,Signed.follow g hq]
  let f := fun a n => act (bare g z.1 a) (seen g (single z.2) n) q
  change offer f (pair u) (pair u) = _
  refine (show offer f (pair u) (pair u) =
      ∑ i : Bool, f (get u i) (0 + single (get u (!i))) from by
        simpa only [zero_add] using offer_pair f u 0).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zero_add]
  exact Marks.congr _ hq fun r hr _ => simple _ _ hr

def straight (z u w v : I × I) (q : I → ℝ) : ℝ≥0∞ :=
  ∑ i : Bool, route g z (turn u i) (seen g (pair v) (pair w)) q

def mixed (z u w v : I × I) (q : I → ℝ) : ℝ≥0∞ :=
  ∑ i : Bool, ∑ j : Bool, route g z (get u i,get w j)
    (seen g (pair v) (single (get u (!i)) + single (get w (!j)))) q

private theorem next_step (hq : 0 ≤ q) (z u w v : I × I) :
    (∑ i : Bool, act (bare g z.1 (get u i))
      (seen g (pair v + single z.2) (pair w + single (get u (!i)))) q) =
        straight g z u w v q + mixed g z u w v q := by
  rw [straight,mixed,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let f := act (bare g z.2 (get u (!i))) (seen g (pair v) (pair w))
  let h := fun j => act (bare g z.2 (get w j))
    (seen g (pair v) (single (get u (!i)) + single (get w (!j))))
  refine (Marks.congr _ hq (H := fun r => f r + ∑ j : Bool, h j r)
    fun r hr _ => first_three g hr z.2 (pair v) w (get u (!i))).trans ?_
  rw [act_add _ (measurable_act _ (measurable_seen ..)),Marks.act_sum _
    Finset.univ (f := h) (fun j _ => measurable_act _ (measurable_seen ..))]
  rfl

/-- The two sums with different destinations are kept separate
until the actual marked arm is known. -/
theorem draw (hq : 0 ≤ q) (z w u v : I × I) :
    seen g (pair z + pair v) (pair w + pair u) q =
      (straight g z u w v q + mixed g z u w v q) +
      (straight g z w u v q + mixed g z w u v q) := by
  rw [show pair z + pair v = pair v + single z.2 + single z.1 from by
    rw [add_assoc,add_comm (pair v),add_comm (single z.2)];rfl,
    first_four g hq,next_step g hq z u w v,next_step g hq z w u v]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse
end
