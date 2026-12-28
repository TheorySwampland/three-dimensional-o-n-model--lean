module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Contact

/-! Compare two single insertions on one layer. For two different
open strands both choices of relative sign contribute. On a common
strand the opposite signs alone supply twice the product weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Second

open StatisticalMechanics PhaseDiagram
open Susceptibility.Average (Rotor)
open Current.Field.Pair
open Current.Field.Pair.Tape (At diagram LabelIndex seen)
open Current.Field.Pair.Trace (openPiece)
open scoped Classical
set_option synthInstance.maxSize 1024

variable {V E : Type} [DecidableEq V] {R : Rotor V E} {n : E ⊕ V → ℕ}
  {P : Stitch (At R n)} {x i : V}

abbrev leg (x : V) : V → ℕ := Pi.single x 1
abbrev both (x i : V) := leg x + leg i
def opposed (x y : V) := decide (y = x)

theorem absent (hxi : x ≠ i) : leg x i = 0 := by simp [leg,hxi.symm]

def first (hxi : x ≠ i) : LabelIndex (both x i) :=
  Slot.old (leg x) i (absent hxi) (Slot.index x)

def last (hxi : x ≠ i) : LabelIndex (both x i) := Slot.fresh (leg x) i (absent hxi)

theorem alternatives (hxi : x ≠ i) (j : LabelIndex (both x i)) :
    j = first hxi ∨ j = last hxi := by
  rcases Slot.cases_label (leg x) i (absent hxi) j with h|⟨u,rfl⟩
  · exact Or.inr h
  rw [Slot.unique x u]
  exact Or.inl rfl

theorem sign_injective (hxi : x ≠ i) :
    Function.Injective (fun j : LabelIndex (both x i) => opposed x j.1) := by
  have hn : opposed x (first hxi).1 ≠ opposed x (last hxi).1 := by
    change opposed x x ≠ opposed x i
    simp [opposed,hxi.symm]
  intro a b h
  rcases alternatives hxi a with rfl|rfl <;> rcases alternatives hxi b with rfl|rfl
  · rfl
  · exact (hn h).elim
  · exact (hn h.symm).elim
  · rfl

variable (hxi : x ≠ i) (e : Marks (At R n) P (leg x)) (t : At R n i)

abbrev added : Marks (At R n) P (both x i) :=
  Slot.attach P (leg x) i (absent hxi) e t

theorem first_seen :
    seen (added hxi e t) (first hxi) = (diagram P).piece (Slot.select P x e).val :=
  Slot.seen_old P (leg x) i (absent hxi) e t (Slot.index x)

theorem last_seen : seen (added hxi e t) (last hxi) = (diagram P).piece t.val :=
  Slot.seen_fresh P (leg x) i (absent hxi) e t

variable [Fintype V] [Fintype E]

theorem used_one (b : V → Bool)
    (hs : seen (added hxi e t) (first hxi) = seen (added hxi e t) (last hxi)) :
    Fintype.card (Tape.pin b (added hxi e t)).Used = 1 := by
  refine Fintype.card_eq_one_iff.mpr ⟨Tape.image b _ (last hxi),fun u => ?_⟩
  obtain ⟨j,rfl⟩ := Tape.image_surjective _ _ u
  rcases alternatives hxi j with rfl|rfl
  · exact Subtype.ext hs
  · rfl

abbrev size (R : Rotor V E) (n : E ⊕ V → ℕ) (x : V) :=
  (Tape.degree (R := R) (n := n) x : ℝ) + 1

theorem exact_price (b : V → Bool) (f : (Tape.pin b (added hxi e t)).Solution) :
    Tape.reward b (added hxi e t) * 2 ^ Fintype.card (Tape.pin b (added hxi e t)).Used *
      size R n i * size R n x = 1 := by
  have hp := denominator_pos (At R n) 0
  have he := Slot.reward_attach P (leg x) i (absent hxi) e t b f
  unfold size added
  rw [he,Slot.denominator_single]
  field_simp

theorem distinct_price (b : V → Bool) (hd : Tape.distinct (added hxi e t)) :
    Tape.reward b (added hxi e t) * 4 * size R n i * size R n x = 1 := by
  obtain ⟨f⟩ := Tape.ordered_solution _ _ (Tape.distinct_ordered _ hd b)
  have he := exact_price hxi e t b f
  have hs : (∑ z, both x i z) = 2 := by
    simp [both,leg,Finset.sum_add_distrib]
  rw [Tape.used_exact _ hd b,hs] at he
  norm_num at he
  exact he

theorem open_pair
    (hu : ∀ j, openPiece (diagram P) (seen (added hxi e t) j)) :
    1 ≤ (Tape.reward (fun _ => true) (added hxi e t) +
          Tape.reward (opposed x) (added hxi e t)) * 2 * size R n i * size R n x := by
  by_cases hs : seen (added hxi e t) (first hxi) = seen (added hxi e t) (last hxi)
  · have ho : Tape.ordered (opposed x) (added hxi e t) := by
      refine ⟨hu,?_⟩
      intro a b _ h hl
      exact ((congrArg (Tape.indexRank _) (sign_injective hxi h)).not_lt hl).elim
    obtain ⟨f⟩ := Tape.ordered_solution _ _ ho
    have he := exact_price hxi e t (opposed x) f
    rw [used_one hxi e t _ hs,pow_one] at he
    refine he.ge.trans ?_
    have hz := Tape.reward_nonneg (fun _ => true) (added hxi e t)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hz) zero_le_two)
      (by unfold size; positivity)) (by unfold size; positivity)
  have hd : Tape.distinct (added hxi e t) := by
    refine ⟨hu,?_⟩
    intro a b h
    rcases alternatives hxi a with rfl|rfl <;> rcases alternatives hxi b with rfl|rfl
    · rfl
    · exact (hs h).elim
    · exact (hs h.symm).elim
    · rfl
  exact le_of_eq (by
    linarith only [distinct_price hxi e t (fun _ => true) hd,
      distinct_price hxi e t (opposed x) hd])

def value (P : Stitch (At R n)) (i : V) (t : At R n i) :=
  if openPiece (diagram P) ((diagram P).piece t.val) then
    1 / (2 * size R n i) else 0

theorem sum_value (P : Stitch (At R n)) (i : V) :
    (∑ t, value P i t) = Tape.ratio (leg i) (fun _ => true) P := by
  rw [Tape.ratio_sum,← Equiv.sum_comp (Slot.select P i) (value P i)]
  exact Finset.sum_congr rfl fun u _ => (Slot.reward_single P i u _).symm

theorem two_single :
    2 * (Tape.reward (fun _ => true) e * value P i t) ≤
      Tape.reward (fun _ => true) (added hxi e t) + Tape.reward (opposed x) (added hxi e t) := by
  have hn := add_nonneg (Tape.reward_nonneg (fun _ => true) (added hxi e t))
    (Tape.reward_nonneg (opposed x) (added hxi e t))
  rw [Slot.reward_single,value]
  split
  · split
    · have ho : ∀ j, openPiece (diagram P) (seen (added hxi e t) j) := by
        intro j
        rcases alternatives hxi j with rfl|rfl
        · rw [first_seen]
          assumption
        rw [last_seen]
        assumption
      have hs := open_pair hxi e t ho
      rw [show 2 * (1 / (2 * ((Tape.degree (R := R) (n := n) x:ℝ)+1)) *
          (1 / (2 * size R n i))) = 1 / (2 * size R n i * size R n x) by
            unfold size; field_simp]
      rw [div_le_iff₀ (by unfold size; positivity)]
      simpa only [mul_assoc] using hs
    · rw [mul_zero,mul_zero]
      exact hn
  · rw [zero_mul,mul_zero]
    exact hn

theorem layer_bound (hxi : x ≠ i) (P : Stitch (At R n)) :
    Tape.ratio (leg x) (fun _ => true) P * Tape.ratio (leg i) (fun _ => true) P ≤
      (Tape.ratio (both x i) (fun _ => true) P + Tape.ratio (both x i) (opposed x) P) / 2 := by
  rw [le_div_iff₀ zero_lt_two,mul_comm _ (2:ℝ),← sum_value P i,Tape.ratio_sum _ (leg x),
    Tape.ratio_sum _ (both x i),Tape.ratio_sum _ (both x i),← Finset.sum_add_distrib]
  let f (u : Marks (At R n) P (both x i)) :=
    Tape.reward (fun _ => true) u + Tape.reward (opposed x) u
  change _ ≤ ∑ u, f u
  rw [← Equiv.sum_comp (Slot.merge P (leg x) i (absent hxi)).symm f,
    Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => two_single hxi u v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Second
end

/-! Apply the comparison of two insertions in each layer, then
sum over the original matching law. All four sign choices reduce
to ordinary charged moments of the physical rotor. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return

open MeasureTheory StatisticalMechanics PhaseDiagram
open Susceptibility.Average (Rotor)
open Current.Field.Pair
open Current.Field.Pair.Tape (At Draw)
open Second (leg both opposed)
open scoped Classical
set_option synthInstance.maxSize 1024

namespace Second

variable {V E : Type} [DecidableEq V] (x i : V)

theorem unit_sign : double i = fun y => Current.Field.Pair.source (leg i y) true := by
  funext y
  by_cases h : y = i <;>
    simp [h,double,unit,leg,Current.Field.Pair.source,XY.Current.Label.sign]

theorem plus : double x + double i =
    fun y => Current.Field.Pair.source (both x i y) true := by
  rw [unit_sign x,unit_sign i]
  funext y
  simp only [both,Pi.add_apply,Current.Field.Pair.source,Nat.cast_add]
  ring

theorem minus (hxi : x ≠ i) : double x - double i =
    fun y => Current.Field.Pair.source (both x i y) (opposed x y) := by
  rw [unit_sign x,unit_sign i]
  funext y
  by_cases hx : y = x
  · subst y
    simp [both,leg,opposed,hxi,Current.Field.Pair.source,XY.Current.Label.sign]
  simp [both,leg,opposed,hx,Current.Field.Pair.source,XY.Current.Label.sign]

variable [Fintype V] [Fintype E] (R : Rotor V E)

def block (b c : V → Bool) (ω : Draw R) :=
  Tape.ratio (both x i) b ω.2.1 * Tape.ratio (both x i) c ω.2.2

theorem block_eq (A B : V → ℤ) (b c : V → Bool)
    (hb : A+B = fun y => Current.Field.Pair.source (both x i y) (b y))
    (hc : A-B = fun y => Current.Field.Pair.source (both x i y) (c y)) :
    Integrable (block x i R b c) (Tape.law R) ∧
      (∫ ω, block x i R b c ω ∂Tape.law R) = R.read (mark A) * R.read (mark B) :=
  Tape.paired_integral R A B _ _ b c hb hc

abbrev direct (_ : V) := true

theorem four (hxi : x ≠ i) :
    let F := block x i R
    let p : V → Bool := direct
    let q := opposed x
    let H := F p p + F p q + F q p + F q q
    Integrable H (Tape.law R) ∧
    (∫ ω, H ω ∂Tape.law R) =
      Tape.N R x i + R.moment x 2 * R.moment i 2 +
      R.moment x 2 * R.moment i 2 + Tape.H R x i := by
  intro F p q H
  have hpp := block_eq x i R (double x + double i) 0 p p
    ((add_zero _).trans (plus x i)) ((sub_zero _).trans (plus x i))
  have hpq := block_eq x i R (double x) (double i) p q (plus x i) (minus x i hxi)
  have hqp := block_eq x i R (double x) (-double i) q p
    ((sub_eq_add_neg ..).symm.trans (minus x i hxi)) ((sub_neg_eq_add ..).trans (plus x i))
  have hqq := block_eq x i R (double x - double i) 0 q q
    ((add_zero _).trans (minus x i hxi)) ((sub_zero _).trans (minus x i hxi))
  have h₂ := hpp.1.add hpq.1
  have h₃ := h₂.add hqp.1
  refine ⟨h₃.add hqq.1,?_⟩
  unfold H F
  rw [integral_add' h₃ hqq.1,integral_add' h₂ hqp.1,integral_add' hpp.1 hpq.1,
    hpp.2,hpq.2,hqp.2,hqq.2,read_zero,read_neg,mark_add,mark_sub,mark_double,mark_double,
    mul_one,mul_one]
  rfl

abbrev single (i : V) (ω : Draw R) :=
  Tape.ratio (leg i) direct ω.2.1 * Tape.ratio (leg i) direct ω.2.2

theorem single_nonneg (ω : Draw R) : 0 ≤ single R i ω :=
  mul_nonneg (Tape.ratio_nonneg ..) (Tape.ratio_nonneg ..)

theorem single_le (ω : Draw R) : single R i ω ≤ 1 :=
  (mul_le_mul (Slot.ratio_le_one ω.2.1 i direct) (Slot.ratio_le_one ω.2.2 i direct)
    (Tape.ratio_nonneg ..) zero_le_one).trans_eq (one_mul 1)

theorem once : Integrable (single R i) (Tape.law R) ∧
    (∫ ω, single R i ω ∂Tape.law R) = R.moment i 2 := by
  have h : Integrable (single R i) (Tape.law R) ∧
      (∫ ω, single R i ω ∂Tape.law R) = R.read (mark (double i)) * R.read (mark 0) :=
    Tape.paired_integral R (double i) 0 (leg i) (leg i) direct direct
      ((add_zero _).trans (unit_sign i)) ((sub_zero _).trans (unit_sign i))
  rw [read_zero,mul_one,mark_double] at h
  exact h

theorem twice (hxi : x ≠ i) (ω : Draw R) :
    let F := block x i R
    let p : V → Bool := direct
    let q := opposed x
    single R x ω * single R i ω ≤ (F p p + F p q + F q p + F q q) ω / 4 := by
  intro F p q
  have hf := layer_bound hxi ω.2.1
  have hg := layer_bound hxi ω.2.2
  refine le_trans ?_ ((mul_le_mul hf hg
    (mul_nonneg (Tape.ratio_nonneg ..) (Tape.ratio_nonneg ..))
    (div_nonneg (add_nonneg (Tape.ratio_nonneg ..) (Tape.ratio_nonneg ..))
      zero_le_two)).trans_eq ?_)
  · unfold single direct
    exact (mul_mul_mul_comm _ _ _ _).le
  simp only [F,block,p,q,Pi.add_apply]
  ring

end Second

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (R : Rotor V E) (x i : V)

theorem first_mean :
    (∫ ω : Draw R, Tape.ratio (Pi.single i 1) (fun _ => true) ω.2.1 *
      Tape.ratio (Pi.single i 1) (fun _ => true) ω.2.2 ∂Tape.law R) = R.moment i 2 :=
  (Second.once i R).2

theorem second_bound (hxi : x ≠ i) :
    (∫ ω : Draw R, (Tape.ratio (Pi.single x 1) (fun _ => true) ω.2.1 *
        Tape.ratio (Pi.single x 1) (fun _ => true) ω.2.2) *
      (Tape.ratio (Pi.single i 1) (fun _ => true) ω.2.1 *
        Tape.ratio (Pi.single i 1) (fun _ => true) ω.2.2) ∂Tape.law R) ≤
      ((Tape.H R x i + Tape.N R x i)/2 + R.moment x 2 * R.moment i 2)/2 := by
  have hi := Second.once i R
  have hx := Second.once x R
  have ht := hx.1.mul_bdd hi.1.aestronglyMeasurable (c := 1)
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Second.single_nonneg i R ω)]
      exact Second.single_le i R ω)
  obtain ⟨hF,he⟩ := Second.four x i R hxi
  refine (integral_mono ht (hF.div_const 4) (Second.twice x i R hxi)).trans_eq ?_
  rw [integral_div,he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return
end
