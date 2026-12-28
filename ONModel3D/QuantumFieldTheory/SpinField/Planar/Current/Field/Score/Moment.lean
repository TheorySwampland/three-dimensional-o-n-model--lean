module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Draw
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section

/-! Both replicas have the same field-edge labels. Follow a strand
to its other endpoint and reverse its orientation while keeping the
rest of the diagram fixed. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score

open StatisticalMechanics PhaseDiagram XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open Pair (Stitch)
open Pair.Tape (Half Bits At place diagram tip_iff dimension dimension_pos)
open scoped Classical

set_option synthInstance.maxSize 1024

variable {V E : Type} {R : Rotor V E} {n : E ⊕ V → ℕ}

abbrev End (n : E ⊕ V → ℕ) := Σ x : V, Fin (n (.inr x))

def leaf (a : End n) : Half n := (⟨.inr a.1,a.2⟩,false)

theorem leaf_injective : Function.Injective (leaf (n := n)) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ he
  have h : (Sigma.mk (.inr x) i : Pair.Tape.Copy n) = ⟨.inr y,j⟩ :=
    congrArg Prod.fst he
  have hx := Sum.inr.inj (Sigma.mk.inj h).1
  subst y
  exact congrArg (Sigma.mk x) (eq_of_heq (Sigma.mk.inj h).2)

theorem leaf_none (R : Rotor V E) (a : End n) : place R (leaf a) = none := rfl

theorem none_leaf {h : Half n} (he : place R h = none) : ∃ a : End n, leaf a = h := by
  obtain ⟨⟨e,i⟩,d⟩ := h
  cases e with
  | inl e => simp [place,Pair.Tape.endpoint] at he
  | inr x =>
    cases d
    · exact ⟨⟨x,i⟩,rfl⟩
    contradiction

variable (P : Stitch (At R n))

def tips : End n ≃ (diagram P).Tip := by
  let f (a : End n) : (diagram P).Tip := ⟨leaf a,(tip_iff P _).mpr (leaf_none R _)⟩
  refine Equiv.ofBijective f ⟨fun _ _ h => leaf_injective (congrArg Subtype.val h),?_⟩
  intro x
  obtain ⟨a,he⟩ := none_leaf ((tip_iff P _).mp x.property)
  exact ⟨a,Subtype.ext he⟩

theorem tip_val (a : End n) : (tips P a).val = leaf a := rfl

variable [Fintype V] [Fintype E]

def mate (a : End n) := (tips P).symm ((diagram P).mate (tips P a))

theorem tip_mate (a : End n) :
    tips P (mate P a) = (diagram P).mate (tips P a) := (tips P).apply_symm_apply _

theorem mate_invol : Function.Involutive (mate P) := by
  intro a
  apply (tips P).injective
  rw [tip_mate,tip_mate,(diagram P).mate_invol]

theorem mate_ne (a : End n) : mate P a ≠ a := fun h =>
  (diagram P).mate_ne (tips P a) ((tip_mate P a).symm.trans (congrArg (tips P) h))

theorem leaf_eq (a b : End n) :
    (diagram P).piece (leaf b) = (diagram P).piece (leaf a) ↔ b = a ∨ b = mate P a := by
  rw [← tip_val P,← tip_val P a,(diagram P).tip_piece_iff,
    ← tip_mate,(tips P).injective.eq_iff,(tips P).injective.eq_iff]

abbrev Orientation := (diagram P).Orientation

def bit (s : Orientation P) (a : End n) := (sign (s.val (leaf a)):ℝ)

omit [Fintype V] [Fintype E] in
theorem bit_sq (s : Orientation P) (a : End n) : bit P s a ^ 2 = 1 := by
  unfold bit
  cases s.val (leaf a) <;> norm_num

theorem bit_mate (s : Orientation P) (a : End n) : bit P s (mate P a) = -bit P s a := by
  unfold bit
  rw [← tip_val P,tip_mate,(diagram P).mate_value,tip_val,sign_not,Int.cast_neg]

def flip (a : End n) := (diagram P).flip ((diagram P).piece (leaf a))

theorem bit_flip (s : Orientation P) (a b : End n) :
    bit P (flip P a s) b = if b = a ∨ b = mate P a then -bit P s b else bit P s b := by
  simp only [bit,flip,(diagram P).flip_apply,leaf_eq]
  split <;> simp [sign_not]

theorem bit_flip_self (s : Orientation P) (a : End n) :
    bit P (flip P a s) a = -bit P s a := by simp [bit_flip]

open scoped BigOperators

theorem orientation_nonempty : Nonempty (Orientation P) :=
  (diagram P).exists_orientation

variable [DecidableEq V]

theorem unpaired {a b : End n} (ha : b ≠ a) (hb : b ≠ mate P a) :
    (𝔼 s : Orientation P, bit P s a * bit P s b) = 0 := by
  have he : (𝔼 s : Orientation P, bit P s a * bit P s b) =
      𝔼 s : Orientation P, -(bit P s a * bit P s b) := by
    refine Fintype.expect_equiv (flip P a) _ _ fun s => ?_
    rw [bit_flip_self,bit_flip,ite_eq_right (not_or.mpr ⟨ha,hb⟩),neg_mul,neg_neg]
  rw [Finset.expect_neg_distrib] at he
  linarith only [he]

theorem paired_value {a b : End n} (ha : b ≠ a) :
    (𝔼 s : Orientation P, bit P s a * bit P s b) =
      if b = mate P a then -1 else 0 := by
  let := orientation_nonempty P
  split
  · next h =>
    subst b
    simp only [bit_mate,mul_neg,← sq,bit_sq,Fintype.expect_const]
  exact unpaired P ha ‹_›

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score
end

/-! Condition first on both matchings and the orientation of the
second one. Reversing one strand at a time evaluates the conditional
second and fourth moments of the field-edge colour excess. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score

open StatisticalMechanics
open Susceptibility.Average (Rotor)
open Pair (Stitch)
open Pair.Tape (At)
open scoped Classical BigOperators

set_option synthInstance.maxSize 1024

private theorem average_eq {Ω : Type} [Fintype Ω] (e : Equiv.Perm Ω) (f g : Ω → ℝ)
    (h : ∀ s, f s + f (e s) = g s + g (e s)) : (𝔼 s, f s) = 𝔼 s, g s := by
  have hp (F : Ω → ℝ) : (𝔼 s, F (e s)) = 𝔼 s, F s :=
    Fintype.expect_equiv e _ _ (fun _ => rfl)
  have ht := congrArg (fun a : Ω → ℝ => 𝔼 s, a s) (funext h)
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,hp f,hp g] at ht
  linarith only [ht]

variable {V E : Type} {R : Rotor V E} {n : E ⊕ V → ℕ}
  (P Q : Stitch (At R n)) (s : Orientation P) (u : Orientation Q) (a : End n)

def colour (a : End n) := bit P s a * bit Q u a

theorem colour_sq : colour P Q s u a ^ 2 = 1 := by
  rw [colour,mul_pow,bit_sq,bit_sq,one_mul]

variable [Fintype V] [Fintype E]

def score := ∑ a, colour P Q s u a

def strand := colour P Q s u a + colour P Q s u (mate P a)

def mass := 1 - bit Q u a * bit Q u (mate P a)

def conditionalMass := ∑ a, mass P Q u a

theorem mass_sq : mass P Q u a ^ 2 = 2 * mass P Q u a := by
  have he : (bit Q u a * bit Q u (mate P a)) ^ 2 = 1 := by
    rw [mul_pow,bit_sq,bit_sq,one_mul]
  unfold mass
  linarith only [he]

theorem colour_strand : colour P Q s u a * strand P Q s u a = mass P Q u a := by
  rw [strand,mul_add,← sq,colour_sq,colour,colour,bit_mate]
  have ht := bit_sq P s a
  unfold mass
  linear_combination -(bit Q u a * bit Q u (mate P a)) * ht

theorem strand_sq : strand P Q s u a ^ 2 = 2 * mass P Q u a := by
  have hm := colour_strand P Q s u a
  rw [strand] at hm ⊢
  linarith only [hm,colour_sq P Q s u a,colour_sq P Q s u (mate P a)]

theorem colour_flip : colour P Q (flip P a s) u a = -colour P Q s u a := by
  rw [colour,colour,bit_flip_self,neg_mul]

theorem score_flip :
    score P Q (flip P a s) u = score P Q s u - 2 * strand P Q s u a := by
  have he (b : End n) :
      colour P Q (flip P a s) u b = colour P Q s u b -
        (if b = a then 2 * colour P Q s u a else 0) -
        (if b = mate P a then 2 * colour P Q s u (mate P a) else 0) := by
    by_cases h : b = a
    · subst b
      rw [colour_flip,ite_eq_left rfl,ite_eq_right (Ne.symm (mate_ne P a))]
      ring
    by_cases h' : b = mate P a
    · subst b
      simp only [colour,bit_flip,h,or_true,ite_false,ite_true]
      ring
    simp [colour,bit_flip,h,h']
  unfold score strand
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_add,sub_add_eq_sub_sub]

private theorem cube_identity (x u r c : ℝ)
    (h₁ : x*r = c) (h₂ : r^2 = 2*c) (h₃ : c^2 = 2*c) :
    x*u^3 + -x*(u-2*r)^3 =
      (3*c*u^2-8*c) + (3*c*(u-2*r)^2-8*c) := by
  linear_combination (6*u^2 - 12*r*u + 8*r^2)*h₁ - 4*c*h₂ - 8*h₃

variable [DecidableEq V]

theorem marked_second :
    (𝔼 s : Orientation P, colour P Q s u a * score P Q s u) = mass P Q u a := by
  let := orientation_nonempty P
  refine (average_eq (flip P a) _ (fun _ => mass P Q u a) (fun s => ?_)).trans
    (Fintype.expect_const _)
  rw [colour_flip,score_flip]
  linarith only [colour_strand P Q s u a]

theorem marked_fourth :
    (𝔼 s : Orientation P, colour P Q s u a * score P Q s u ^ 3) =
      3 * mass P Q u a * (𝔼 s : Orientation P, score P Q s u ^ 2) - 8 * mass P Q u a := by
  let := orientation_nonempty P
  refine (average_eq (flip P a) _
    (fun s => 3 * mass P Q u a * score P Q s u ^ 2 - 8 * mass P Q u a)
    (fun s => ?_)).trans ?_
  · rw [colour_flip,score_flip]
    exact cube_identity _ _ _ _ (colour_strand ..) (strand_sq ..) (mass_sq ..)
  rw [Finset.expect_sub_distrib,Fintype.expect_const,← Finset.mul_expect]

theorem conditional_second :
    (𝔼 s : Orientation P, score P Q s u ^ 2) = conditionalMass P Q u := by
  calc
    _ = 𝔼 s : Orientation P, ∑ a, colour P Q s u a * score P Q s u := by
      simp only [← Finset.sum_mul,score,sq]
    _ = _ := by simp only [Finset.expect_sum_comm,marked_second,conditionalMass]

theorem conditional_fourth :
    (𝔼 s : Orientation P, score P Q s u ^ 4) = 3 * conditionalMass P Q u ^ 2 - 8 * conditionalMass P Q u := by
  calc
    _ = 𝔼 s : Orientation P, ∑ a, colour P Q s u a * score P Q s u ^ 3 := by
      simp only [← Finset.sum_mul,score,pow_succ' _ 3]
    _ = _ := by
      simp only [Finset.expect_sum_comm,marked_fourth,conditional_second]
      rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum]
      unfold conditionalMass
      ring

def common := (∑ a : End n, if mate P a = mate Q a then (1:ℝ) else 0) / 2

theorem common_nonneg : 0 ≤ common P Q :=
  div_nonneg (Finset.sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl) zero_le_two

theorem conditional_mean :
    (𝔼 u : Orientation Q, conditionalMass P Q u) = Fintype.card (End n) + 2 * common P Q := by
  let := orientation_nonempty Q
  have h (a : End n) :
      (𝔼 u : Orientation Q, mass P Q u a) =
        1 + (if mate P a = mate Q a then (1:ℝ) else 0) := by
    unfold mass
    rw [Finset.expect_sub_distrib,Fintype.expect_const,paired_value Q (mate_ne P a)]
    split <;> norm_num
  unfold conditionalMass
  rw [Finset.expect_sum_comm]
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  unfold common
  ring

theorem mean_second :
    (𝔼 u : Orientation Q, 𝔼 s : Orientation P, score P Q s u ^ 2) =
      Fintype.card (End n) + 2 * common P Q := by
  simp only [conditional_second,conditional_mean]

private theorem sq_average {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) :
    (𝔼 i, f i)^2 ≤ 𝔼 i, f i ^ 2 := by
  let c := 𝔼 i, f i
  have h : 0 ≤ 𝔼 i, ((f i)^2 - 2*c*f i + c^2) :=
    Finset.expect_nonneg fun i _ => by linarith only [sq_nonneg (f i - c)]
  rw [Finset.expect_add_distrib,Finset.expect_sub_distrib,← Finset.mul_expect,
    Fintype.expect_const] at h
  unfold c at h
  linarith only [h]

/-- This polynomial is the fourth colour factorial plus six times the
number of field labels. -/
def fourth (M x : ℝ) := x^4 - 6*M*x^2 + 3*M^2 + 8*x^2

theorem common_bound :
    12 * common P Q ^ 2 ≤ 𝔼 u : Orientation Q, 𝔼 s : Orientation P,
      fourth (Fintype.card (End n)) (score P Q s u) := by
  let := orientation_nonempty P
  let := orientation_nonempty Q
  have ht := sq_average (fun u => conditionalMass P Q u)
  rw [conditional_mean] at ht
  simp only [fourth,Finset.expect_add_distrib,Finset.expect_sub_distrib,
    ← Finset.mul_expect,Fintype.expect_const,conditional_second,conditional_fourth,
    conditional_mean]
  linarith only [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score
end
