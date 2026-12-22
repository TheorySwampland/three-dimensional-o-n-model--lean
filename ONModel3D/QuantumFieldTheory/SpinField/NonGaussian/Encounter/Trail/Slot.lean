module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Cut

/-! Local pairing counts for any number of exterior labels. This is
the factorial cancellation used by the one-trail expansion, with the
unused external labels carried through each departure. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail

open Bridge Bridge.Orientation Bridge.Arm Bridge.Loop

variable {I : Type} [DecidableEq I]
local notation "B" => List (I × I)

theorem count_cast (P : List I) (a : I) : (P.count a : ℝ) = multiplicity a P := by
  induction P with
  | nil => simp
  | cons x P ih =>
    rw [List.count_cons,Nat.cast_add,multiplicity_cons,Int.cast_add,ih]
    by_cases h : x = a <;> simp [leg,h,add_comm]

theorem incidence_cons (l : B) (a : I) (P N : List I) :
    (incidence l ((a::P)++N) a : ℝ) =
      degree a l + 1 + multiplicity a P + multiplicity a N := by
  simp only [incidence,List.cons_append,List.count_cons,List.count_append,beq_self_eq_true,
    ite_true,Nat.cast_add,Nat.cast_one,count_cast,degreeNat_cast]
  ring

theorem incidence_pos (l : B) (a : I) (P N : List I) :
    0 < (incidence l ((a::P)++N) a : ℝ) := by
  rw [incidence_cons]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos (degree_nonneg a l) zero_lt_one) (multiplicity_nonneg _ _))
    (multiplicity_nonneg _ _)

variable [Fintype I]

theorem slots_perm (l : B) {P Q : List I} (h : P.Perm Q) :
    slots l P = slots l Q := by
  unfold slots incidence
  simp only [h.count_eq]

theorem remove_two (l w : B) (a : I) (P Q : List I)
    (h : ∀ v, incidence l P v = incidence w Q v + (if a = v then 2 else 0)) :
    slots l P = (incidence l P a : ℝ) / 2 * slots w Q := by
  let c := (incidence l P a : ℝ) / 2
  have he (v : I) :
      halfFact (incidence l P v) = (if a = v then c else 1) * halfFact (incidence w Q v) := by
    rw [h v]
    by_cases hv : a = v
    · subst v
      unfold c
      rw [h a,ite_eq_left rfl,ite_eq_left rfl,halfFact,Nat.cast_add,Nat.cast_ofNat]
    · rw [ite_eq_right hv,ite_eq_right hv,Nat.add_zero,one_mul]
  rw [slots]
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_ite_eq,ite_eq_left (Finset.mem_univ _)]
  rfl

theorem slots_depart {l w : B} {a x : I} (h : Deletes l w a x) (P N : List I) :
    slots l ((a::P)++N) = (incidence l ((a::P)++N) a : ℝ) / 2 *
      slots w ((x::P)++N) := by
  apply remove_two
  intro v
  simp only [incidence,List.cons_append,List.count_cons,beq_iff_eq,h v]
  split_ifs <;> omega

theorem slots_pair (l : B) (a : I) (P N : List I) :
    slots l ((a::P)++(a::N)) = (incidence l ((a::P)++(a::N)) a : ℝ) / 2 *
      slots l (P++N) := by
  apply remove_two
  intro v
  simp only [incidence,List.count_append,List.count_cons,beq_iff_eq]
  split_ifs <;> omega

theorem slots_grow (l : B) (a : I) (P : List I) :
    slots l (a::a::P) = ((incidence l P a : ℝ) / 2 + 1) * slots l P := by
  have h := slots_pair l a [] P
  simp only [List.nil_append,List.cons_append] at h
  have he : incidence l (a::a::P) a = incidence l P a + 2 := by
    simp [incidence]; omega
  rw [he,Nat.cast_add,Nat.cast_ofNat] at h
  exact h.trans (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail
