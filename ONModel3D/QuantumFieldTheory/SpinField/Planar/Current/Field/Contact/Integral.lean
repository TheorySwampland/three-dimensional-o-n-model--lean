module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Contact.Cost
import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

/-! Index the surviving contacts by ordered field ends. Two marks
using the same ordered pair use exactly the same two strands. Each
mark has at most four choices of the first field end. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Contact

open StatisticalMechanics
open Susceptibility.Average (Rotor)
open Pair Pair.Tape
open Score (End leaf mate up active)
open scoped Classical

set_option synthInstance.maxSize 1024

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {R : Rotor V E}
  {n : E ⊕ V → ℕ} {P : Stitch (At R n)} (Q : Stitch (At R n)) {x : V}

def slotList (u : SlotAt P x) : ListAt P (one x) := fun _ => u

def traced (u : SlotAt P x) : Marks (At R n) P (width (one x)) :=
  encode (one x) (slotList u)

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem single_eq (u : ListAt P (one x)) : slotList (x := x) (u 0) = u := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem traced_injective : Function.Injective (traced (P := P) (x := x)) := by
  intro u v h
  exact congrFun (encode_inj (one x) (one_inj x) h) 0

def follows (u : SlotAt P x) (a : End n) := separateAt Q (traced u) a

def link (P : Stitch (At R n)) (x : V) (a : End n) :=
  ∑ u : SlotAt P x, if follows Q u a then cost (R := R) (n := n) x else 0

omit [DecidableEq V] in
theorem active_iff (u : SlotAt P x) (a : End n) :
    active (pin up (traced u)) a ↔
    ∃ d, strand P x u.val d = (diagram P).piece (leaf a) := by
  rw [Score.active,touched_iff]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,d,rfl⟩ := which_all _ i
    rw [traced,seen_eq _ _ (one_inj x)] at hi
    exact ⟨d,hi⟩
  rintro ⟨d,hd⟩
  refine ⟨which (one x) 0 d,?_⟩
  rw [traced,seen_eq _ _ (one_inj x)]
  exact hd

theorem paid_eq (x : V) (P : Stitch (At R n)) :
    paid (R := R) (width (one x)) ⟨n,Q,P⟩ = ∑ a : End n, link Q P x a := by
  let S := Finset.univ.image (traced (P := P) (x := x))
  have hz (e : Marks (At R n) P (width (one x))) (_ : e ∈ Finset.univ)
      (he : e ∉ S) :
      reward up e * crossing Q (k := width (one x)) ⟨P,e⟩ = 0 := by
    have hn : ¬distinct e := by
      intro h
      apply he
      refine Finset.mem_image.mpr ⟨recover (one x) e h 0,Finset.mem_univ _,?_⟩
      exact (congrArg (encode (one x)) (single_eq (x := x) (recover (one x) e h))).trans
        (encode_recover _ e (one_inj x) h)
    rw [zero_price _ e hn (d := true) (fun _ => rfl),zero_mul]
  change (∑ e : Marks (At R n) P (width (one x)),
    reward up e * crossing Q (k := width (one x)) ⟨P,e⟩) = _
  rw [← Finset.sum_subset (Finset.subset_univ S) hz]
  unfold S link
  rw [Finset.sum_image traced_injective.injOn,Finset.sum_comm (s := Finset.univ (α := End n))]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h : distinct (traced u) := one_distinct x _
  rw [distinct_price _ _ (one_inj x) h,Fin.prod_univ_one,crossing,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [follows,mul_ite,mul_one,mul_zero,one]
  exact ite_cond_congr rfl

omit [DecidableEq V] in
theorem same {y : V} {u : SlotAt P x} {v : SlotAt P y} {a : End n}
    (hu : follows Q u a) (hv : follows Q v a) :
    ∀ d, ∃ e, strand P x u.val d = strand P y v.val e := by
  obtain ⟨i,hi⟩ := (active_iff u a).mp hu.1
  obtain ⟨j,hj⟩ := (active_iff u _).mp hu.2.1
  obtain ⟨p,hp⟩ := (active_iff v a).mp hv.1
  obtain ⟨q,hq⟩ := (active_iff v _).mp hv.2.1
  have he : i ≠ j := fun h => hu.2.2 (hi.symm.trans
    ((congrArg (strand P x u.val) h).trans hj))
  intro d
  have hd : d = i ∨ d = j := by cases d <;> cases i <;> cases j <;> simp_all
  rcases hd with rfl|rfl
  · exact ⟨p,hi.trans hp.symm⟩
  exact ⟨q,hj.trans hq.symm⟩

theorem four_ends (u : SlotAt P x) :
    (Finset.univ.filter (follows Q u)).card ≤ 4 := by
  have h (c : (diagram P).Piece) :
      (Finset.univ.filter (fun a : End n => (diagram P).piece (leaf a) = c)).card ≤ 2 := by
    by_cases he : ∃ b : End n, (diagram P).piece (leaf b) = c
    · obtain ⟨b,rfl⟩ := he
      refine (Finset.card_le_card (t := {b,mate P b}) ?_).trans Finset.card_le_two
      intro a ha
      simpa only [Finset.mem_insert,Finset.mem_singleton] using
        (Score.leaf_eq P b a).mp (Finset.mem_filter.mp ha).2
    have hz : (Finset.univ.filter (fun a : End n =>
        (diagram P).piece (leaf a) = c)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun a ha => he ⟨a,(Finset.mem_filter.mp ha).2⟩
    simp [hz]
  let y (d : Bool) := Finset.univ.filter fun a : End n =>
    (diagram P).piece (leaf a) = strand P x u.val d
  have hs : (Finset.univ.filter (follows Q u)) ⊆ y false ∪ y true := by
    intro a ha
    obtain ⟨d,hd⟩ := (active_iff u a).mp (Finset.mem_filter.mp ha).2.1
    have hy : a ∈ y d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd.symm⟩
    cases d
    · exact Finset.mem_union_left _ hy
    exact Finset.mem_union_right _ hy
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (h _) (h _)))

theorem pair_cost (t : Fin 2 → V) (f : ListAt P t) :
    (∑ a : End n,
      (if follows Q (f 0) a then cost (R := R) (n := n) (t 0) else 0) *
      (if follows Q (f 1) a then cost (R := R) (n := n) (t 1) else 0)) ≤
    4 * (if samePair (marks t f 0) (marks t f 1) then pairPrice R n t else 0) := by
  let S := Finset.univ.filter (follows Q (f 0))
  have hb : (∑ _a ∈ S, pairPrice R n t) ≤ 4 * pairPrice R n t := by
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast four_ends Q (f 0)) (price_pos t R n).le
  by_cases hd : samePair (marks t f 0) (marks t f 1)
  · rw [ite_eq_left hd]
    refine le_trans ?_ hb
    unfold S
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : follows Q (f 0) a
    · rw [ite_eq_left ha,ite_eq_left ha]
      by_cases hu : follows Q (f 1) a
      · rw [ite_eq_left hu,pairPrice,Fin.prod_univ_two]
      rw [ite_eq_right hu,mul_zero]
      exact (price_pos t R n).le
    rw [ite_eq_right ha,zero_mul,ite_eq_right ha]
  rw [ite_eq_right hd,mul_zero]
  refine le_of_eq (Finset.sum_eq_zero fun a _ => ?_)
  by_cases ha : follows Q (f 0) a
  · rw [ite_eq_right (show ¬follows Q (f 1) a from fun h => hd (same Q ha h)),mul_zero]
  rw [ite_eq_right ha,zero_mul]

theorem link_bound (P : Stitch (At R n)) (t : Fin 2 → V) :
    (∑ a : End n, link Q P (t 0) a * link Q P (t 1) a) ≤ 4 * doubled P t := by
  let J (i : Fin 2) (z : SlotAt P (t i)) (a : End n) :=
    if follows Q z a then cost (R := R) (n := n) (t i) else 0
  have he (a : End n) :
      link Q P (t 0) a * link Q P (t 1) a =
        ∑ f : ListAt P t, J 0 (f 0) a * J 1 (f 1) a := by
    let e := piFinTwoEquiv (fun i => SlotAt P (t i))
    rw [link,link,Finset.sum_mul_sum]
    exact Eq.trans (Fintype.sum_prod_type (fun z : SlotAt P (t 0) × SlotAt P (t 1) =>
      J 0 z.1 a * J 1 z.2 a)).symm (e.sum_comp _).symm
  simp_rw [he]
  rw [Finset.sum_comm,doubled,Finset.mul_sum]
  exact Finset.sum_le_sum fun f _ => pair_cost Q t f

def repeats (P : Stitch (At R n)) :=
  ∑ x, ∑ y, doubled P ![x,y]

def contacts (ω : Draw R) := ∑ x, paid (width (one x)) ω

theorem contacts_nonneg (ω : Draw R) : 0 ≤ contacts ω :=
  Finset.sum_nonneg fun _ _ => paid_nonneg ..

theorem repeats_nonneg (P : Stitch (At R n)) : 0 ≤ repeats P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => doubled_nonneg ..

theorem contacts_sq (ω : Draw R) :
    contacts ω ^ 2 ≤ Score.fields ω * (4 * repeats ω.2.2) := by
  let g (x : V) := link ω.2.1 ω.2.2 x
  have he : contacts ω = ∑ a : End ω.1, ∑ x, g x a := by
    obtain ⟨n,P,Q⟩ := ω
    dsimp only [contacts,g]
    simp_rw [paid_eq]
    exact Finset.sum_comm
  have h₀ : (∑ a : End ω.1, ∑ x, g x a) ^ 2 ≤
      Score.fields ω * ∑ a : End ω.1, (∑ x, g x a) ^ 2 := by
    have ht := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : End ω.1 => (1:ℝ))
      (fun a => ∑ x, g x a)
    simpa only [Score.fields,one_pow,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      mul_one] using ht
  rw [he]
  refine h₀.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  simp only [sq,Finset.sum_mul_sum]
  simp only [repeats,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun y _ => link_bound ω.2.1 ω.2.2 ![x,y]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Contact
end

/-! Cauchy for the contact cost. The multiplicity of the field
ends is unbounded, so only integrability of the diagonal entries
and of the mixed entry is used. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Contact

open MeasureTheory StatisticalMechanics
open Susceptibility.Average (Rotor)
open Pair.Tape
open Score (payment payment_nonneg fields)
open scoped Classical

private theorem form_nonneg {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : w^2 ≤ u*v)
    (t : ℝ) : 0 ≤ t*t*u + 2*t*w + v := by
  rcases hu.eq_or_lt with he|he
  · rw [← he,zero_mul] at hw
    have hz : w = 0 := sq_eq_zero_iff.mp (le_antisymm hw (sq_nonneg _))
    rwa [← he,hz,mul_zero,mul_zero,add_zero,zero_add]
  apply nonneg_of_mul_nonneg_right _ he
  linarith only [sq_nonneg (t*u+w),hw]

theorem integral_square {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g w : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hw : Integrable w μ)
    (pf : ∀ ω, 0 ≤ f ω) (pg : ∀ ω, 0 ≤ g ω) (pw : ∀ ω, w ω ^ 2 ≤ f ω * g ω) :
    (∫ ω, w ω ∂μ)^2 ≤ (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ := by
  have ht (t : ℝ) : 0 ≤ (∫ ω, f ω ∂μ) * (t*t) + (2 * ∫ ω, w ω ∂μ) * t +
      ∫ ω, g ω ∂μ := by
    have h : 0 ≤ ∫ ω, (t*t*f ω + 2*t*w ω + g ω) ∂μ :=
      integral_nonneg fun ω => form_nonneg (pf ω) (pg ω) (pw ω) t
    have i₁ := hf.const_mul (t*t)
    have i₂ := hw.const_mul (2*t)
    have i : Integrable (fun ω => t*t*f ω + 2*t*w ω) μ := i₁.add i₂
    rw [integral_add i hg,integral_add i₁ i₂,integral_const_mul,integral_const_mul] at h
    linarith only [h]
  have h := discrim_le_zero ht
  rw [discrim] at h
  linarith only [h]

set_option synthInstance.maxSize 1024

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

def collision := ∑ x, ∑ y, repeated ![x,y] R

theorem repeats_integrable :
    Integrable (fun ω : Draw R => repeats ω.2.2) (law R) := by
  unfold repeats
  exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    repeated_integrable _ R

theorem contacts_integrable : Integrable contacts (law R) :=
  integrable_finsetSum _ fun _ _ => paid_integrable R _

theorem mean_repeats :
    (∫ ω : Draw R, repeats ω.2.2 ∂law R) = collision R := by
  rw [show (fun ω : Draw R => repeats ω.2.2) = fun ω =>
      ∑ x : V, ∑ y : V, doubled ω.2.2 ![x,y] from rfl]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ =>
    repeated_integrable ![x,y] R)),collision]
  exact Finset.sum_congr rfl fun _ _ =>
    integral_finsetSum _ (fun _ _ => repeated_integrable _ R)

theorem collision_nonneg : 0 ≤ collision R := by
  rw [← mean_repeats]
  exact integral_nonneg fun _ => repeats_nonneg _

theorem contacts_bound :
    (∫ ω, contacts ω ∂law R) ^ 2 ≤ Score.firstValue R 1 1 * (4 * collision R) := by
  have ht := integral_square (Score.fields_mean R).1 ((repeats_integrable R).const_mul 4)
    (contacts_integrable R) (fun _ => Nat.cast_nonneg _)
    (fun _ => mul_nonneg (by norm_num) (repeats_nonneg _)) contacts_sq
  rwa [integral_const_mul,mean_repeats,(Score.fields_mean R).2] at ht

def charge := ∑ x, ∫ ω, payment (width (one x)) ω ∂law R

theorem charge_nonneg : 0 ≤ charge R :=
  Finset.sum_nonneg fun _ _ => integral_nonneg (payment_nonneg _)

theorem charge_bound :
    charge R ^ 2 ≤ 16 * Score.firstValue R 1 1 * collision R := by
  have he : charge R ≤ 2 * ∫ ω, contacts ω ∂law R := by
    unfold contacts
    rw [integral_finsetSum _ (fun x _ => paid_integrable R x),Finset.mul_sum]
    exact Finset.sum_le_sum (fun x _ => mean_bound R x)
  have ht := pow_le_pow_left₀ (charge_nonneg R) he 2
  linarith only [ht,contacts_bound R]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Contact
end
