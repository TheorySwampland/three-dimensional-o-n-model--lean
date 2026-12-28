module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Slot

/-! The ranks of two segments on a common strand are unequal if the
segments are at distinct sites. This removes all possible ties in
the alternating tuples used to test the physical charge square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape

open StatisticalMechanics PhaseDiagram XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open Trace (Strand openPiece root rank)
open scoped Classical

set_option synthInstance.maxSize 1024

variable {V E : Type} {R : Rotor V E} {n : E ⊕ V → ℕ}
  {P : Stitch (At R n)} {m : ℕ} {k : V → ℕ} (e : Marks (At R n) P k)

variable [Fintype V] [Fintype E]

theorem index_place (i : LabelIndex k) (c : Strand (diagram P)) (hc : seen e i = c.val) :
    place R ((diagram P).step^[indexRank e i] (root c).val) = some i.1 := by
  rcases (index_occurs e i c hc).2.2 with h|h
  · rw [h,place_half]
  rw [h,mate_half,place_half]

variable (t : Fin m → V) (f : ListAt P t)

def marks (i : Fin m) := asMark P ⟨t i,f i⟩

theorem seen_eq (ht : Function.Injective t) (i : Fin m) (a : Bool) :
    seen (encode t f) (which t i a) = (marks t f i).strand a := by
  rw [seen,which_half _ _ ht]
  rfl

theorem rank_eq (ht : Function.Injective t) (i : Fin m) (a : Bool) :
    indexRank (encode t f) (which t i a) = (marks t f i).rank a := by
  let c := asStrand P (t i) (f i) a
  rw [index_eq _ _ c (seen_eq t f ht i a),which_half _ _ ht]
  rfl

theorem marked_open (i : Fin m) (a : Bool) :
    openPiece (diagram P) ((marks t f i).strand a) := (f i).property.2 a

theorem rank_ne (ht : Function.Injective t) (i j : Fin m) (hi : i ≠ j) (a b : Bool)
    (he : (marks t f i).strand a = (marks t f j).strand b) :
    (marks t f i).rank a ≠ (marks t f j).rank b := by
  let c := asStrand P (t i) (f i) a
  have hx := index_place (encode t f) _ c (seen_eq t f ht i a)
  have hy := index_place (encode t f) _ c ((seen_eq t f ht j b).trans he.symm)
  rw [rank_eq _ _ ht] at hx hy
  intro h
  rw [h] at hx
  exact hi (ht (Option.some.inj (hx.symm.trans hy)))

theorem between (ht : Function.Injective t) (ha : Overlap.alternating (marks t f))
    (i j : Fin m) (hij : i < j) (h : parity i = parity j) (a b : Bool)
    (he : (marks t f i).strand a = (marks t f j).strand b) :
    ∃ k d, (marks t f k).strand d = (marks t f i).strand a ∧
      ((marks t f i).rank a < (marks t f k).rank d ∧ (marks t f k).rank d < (marks t f j).rank b ∨
       (marks t f j).rank b < (marks t f k).rank d ∧ (marks t f k).rank d < (marks t f i).rank a) := by
  have hp : i.val % 2 = j.val % 2 := by
    have hx : i.val % 2 = 0 ↔ j.val % 2 = 0 := by simpa [parity] using h
    omega
  obtain ⟨k,hik,hkj,d,hd,hb⟩ := ha i j hij hp a b he
  exact ⟨k,d,hd,by
    have h₁ := rank_ne t f ht i k hik.ne a d hd.symm
    have h₂ := rank_ne t f ht k j hkj.ne d b (hd.trans he)
    omega⟩

theorem alt_ordered (ht : Function.Injective t) (ha : Overlap.alternating (marks t f)) :
    ordered (signs t) (encode t f) := by
  constructor
  · intro u
    obtain ⟨i,a,rfl⟩ := which_all t u
    rw [seen_eq t f ht]
    exact marked_open t f i a
  intro u v
  obtain ⟨i,a,rfl⟩ := which_all t u
  obtain ⟨j,b,rfl⟩ := which_all t v
  rw [seen_eq t f ht,seen_eq t f ht,rank_eq t f ht,rank_eq t f ht]
  change _ → signs t (t i) = signs t (t j) → _ → _
  rw [signs_at t ht,signs_at t ht]
  intro he h hlt
  rcases lt_trichotomy i j with hij|rfl|hij
  · obtain ⟨k,d,hd,hb⟩ := between t f ht ha i j hij h a b he
    refine ⟨which t k d,?_⟩
    rw [seen_eq t f ht,rank_eq t f ht]
    exact ⟨hd,by omega⟩
  · have : a = b := (marks t f i).strand.injective he
    subst b
    exact (lt_irrefl _ hlt).elim
  obtain ⟨k,d,hd,hb⟩ := between t f ht ha j i hij h.symm b a he.symm
  refine ⟨which t k d,?_⟩
  rw [seen_eq t f ht,rank_eq t f ht]
  exact ⟨hd.trans he.symm,by omega⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape
end

/-! Local factorials supply exactly the cost of the two marked
segments. The power of two compensates for prescribing the
orientations of all strands that are touched. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape

open StatisticalMechanics PhaseDiagram XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open scoped Classical

set_option synthInstance.maxSize 1024

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {R : Rotor V E} {n : E ⊕ V → ℕ} {P : Stitch (At R n)}
  {m : ℕ} (t : Fin m → V)

theorem local_cost (R : Rotor V E) (n : E ⊕ V → ℕ) (x : V) :
    cost (R := R) (n := n) x * localFactor (At R n x) 2 * 2^2 =
      localFactor (At R n x) 0 := by
  unfold cost localFactor degree
  rw [Nat.add_zero,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem product_cost (R : Rotor V E) (n : E ⊕ V → ℕ) (ht : Function.Injective t) :
    (∏ i, cost (R := R) (n := n) (t i)) =
      ∏ x, if x ∈ Set.range t then cost (R := R) (n := n) x else 1 := by
  have hs : (Finset.univ.filter fun x => x ∈ Set.range t) = Finset.univ.image t := by
    ext x; simp
  rw [← Finset.prod_filter,hs,Finset.prod_image ht.injOn]

theorem exact_price (R : Rotor V E) (n : E ⊕ V → ℕ) (ht : Function.Injective t) :
    (∏ i, cost (R := R) (n := n) (t i)) * denominator (At R n) (width t) *
      2 ^ (∑ x, width t x) = denominator (At R n) 0 := by
  rw [product_cost t R n ht,denominator,denominator,← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  by_cases hx : x ∈ Set.range t
  · simpa only [width,hx,ite_true,Pi.zero_apply] using local_cost R n x
  simp [width,hx]

variable {k : V → ℕ}

def reward (b : V → Bool) (e : Marks (At R n) P k) :=
  positions R n k b P e * denominator (At R n) 0 /
    (denominator (At R n) k * dimension P)

theorem positions_nonneg (b : V → Bool) (e : Marks (At R n) P k) :
    0 ≤ positions R n k b P e :=
  Finset.sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl

theorem reward_nonneg (b : V → Bool) (e : Marks (At R n) P k) :
    0 ≤ reward b e := div_nonneg
      (mul_nonneg (positions_nonneg _ _) (denominator_pos _ _).le)
      (mul_pos (denominator_pos _ _) (dimension_pos _)).le

theorem ratio_sum (P : Stitch (At R n)) (k : V → ℕ) (b : V → Bool) :
    ratio k b P = ∑ e : Marks (At R n) P k, reward b e := by
  simp only [reward,← Finset.sum_div,← Finset.sum_mul,ratio,marked,intensity]
  rw [div_div_eq_mul_div,div_mul_eq_mul_div,div_div]

theorem observed_eq (ht : Function.Injective t) (b : V → Bool)
    (e : Marks (At R n) P (width t)) (f : (pin b e).Solution) :
    reward b e * 2 ^ Fintype.card (pin b e).Used =
      (∏ i, cost (R := R) (n := n) (t i)) * 2 ^ (∑ x, width t x) := by
  rw [reward,div_mul_eq_mul_div,mul_right_comm (positions ..),exact_count b e f,
    div_eq_iff (mul_pos (denominator_pos _ _) (dimension_pos _)).ne',
    ← exact_price t R n ht]
  ring

theorem observed (ht : Function.Injective t) (f : ListAt P t)
    (ha : Overlap.alternating (marks t f)) :
    (∏ i, cost (R := R) (n := n) (t i)) ≤ reward (signs t) (encode t f) := by
  have hf := ordered_solution _ _ (alt_ordered t f ht ha)
  have he := count_le _ _ hf
  rw [reward,le_div_iff₀ (mul_pos (denominator_pos _ _) (dimension_pos _))]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (denominator_pos _ _).le) (Finset.prod_nonneg fun _ _ => (cost_pos _).le)).trans_eq ?_
  rw [← exact_price t R n ht]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape
end
