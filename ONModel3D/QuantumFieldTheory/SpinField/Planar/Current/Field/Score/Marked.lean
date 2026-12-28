module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score.Common

/-! Conditional two-tip coefficients. An unmarked strand may be
reversed independently. A layer carrying a single two-leg insertion
can affect only one strand. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score

open StatisticalMechanics PhaseDiagram XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open Pair Pair.Tape
open scoped Classical BigOperators

set_option synthInstance.maxSize 1024

section

variable {H : Type} {G : Segment.Diagram H} (S : Pin G) (x : S.Free)

def turn := fun s => S.turn s (fun c => decide (c = x))

theorem turn_apply (s : S.Solution) (h : H) :
    (turn S x s).val h = if G.piece h = x.val then !(s.val h) else s.val h := by
  by_cases he : S.touched (G.piece h)
  · rw [S.fixed _ s he,ite_eq_right (show G.piece h ≠ x.val from fun e =>
      x.property (e ▸ he))]
  have hu : (⟨G.piece h,he⟩ : S.Free) = x ↔ G.piece h = x.val := Subtype.ext_iff
  rw [turn,S.turn_free _ _ ⟨_,he⟩ _ rfl]
  simp only [decide_eq_true_eq,hu]

def switch (x : S.Free) : Equiv.Perm S.Solution :=
  Function.Involutive.toPerm (turn S x) (by
    intro s
    refine Subtype.ext (funext fun h => ?_)
    simp only [turn_apply]
    split <;> simp)

variable [Fintype H]

def complete (s : S.Solution) : G.Orientation := by
  let a h := if S.touched (G.piece h) then G.reference.val h else s.val h
  refine ⟨a,?_,?_⟩
  · intro h
    simp only [a,G.piece_rev,s.property.1,G.reference.property.1]
    split <;> rfl
  intro h hp
  simp only [a,G.piece_pair]
  split
  · exact G.reference.property.2 h hp
  next he =>
    apply s.property.2.1 h hp
    cases ht : S.mark h with
    | none => rfl
    | some b => exact (he ⟨_,_,rfl,ht⟩).elim

theorem complete_eq (s : S.Solution) (h : H) (he : ¬S.touched (G.piece h)) :
    (complete S s).val h = s.val h := ite_eq_right he

end

variable {V E : Type} {R : Rotor V E} {n : E ⊕ V → ℕ} {P : Stitch (At R n)}
  {S : Pin (diagram P)} {a d : End n}

def active (S : Pin (diagram P)) (a : End n) := S.touched ((diagram P).piece (leaf a))

def spin (s : S.Solution) (a : End n) : ℝ := sign (s.val (leaf a))

theorem spin_sq (s : S.Solution) (a : End n) : spin s a ^ 2 = 1 := by
  unfold spin
  cases s.val (leaf a) <;> norm_num

variable [Fintype V] [Fintype E]

theorem spin_mate (s : S.Solution) (ha : ¬active S a) :
    spin s (mate P a) = -spin s a := by
  have ht := bit_mate P (complete S s) a
  have he : (diagram P).piece (leaf (mate P a)) = (diagram P).piece (leaf a) :=
    (leaf_eq P _ _).mpr (.inr rfl)
  have hd : ¬active S (mate P a) := by unfold active; rw [he]; exact ha
  rw [bit,bit,complete_eq _ _ _ hd,complete_eq _ _ _ ha] at ht
  exact ht

variable [DecidableEq V]

def coefficient (S : Pin (diagram P)) (a d : End n) :=
  𝔼 s : S.Solution, spin s a * spin s d

theorem off_zero (ha : ¬active S a)
    (he : (diagram P).piece (leaf d) ≠ (diagram P).piece (leaf a)) :
    coefficient S a d = 0 := by
  let x : S.Free := ⟨(diagram P).piece (leaf a),ha⟩
  have ht : coefficient S a d = 𝔼 s : S.Solution, -(spin s a * spin s d) := by
    refine Fintype.expect_equiv (switch S x) _ _ fun s => ?_
    change spin s a * spin s d = -(spin (turn S x s) a * spin (turn S x s) d)
    simp only [spin,turn_apply,x,ite_true,ite_eq_right he,sign_not,Int.cast_neg,
      neg_mul,neg_neg]
  rw [Finset.expect_neg_distrib] at ht
  change coefficient S a d = -coefficient S a d at ht
  linarith only [ht]

theorem coefficient_symm : coefficient S d a = coefficient S a d := by
  simp only [coefficient,mul_comm]

theorem coefficient_sq [Nonempty S.Solution] : coefficient S a d ^ 2 ≤ 1 := by
  have hi (s : S.Solution) : (spin s a * spin s d)^2 = 1 := by
    rw [mul_pow,spin_sq,spin_sq,one_mul]
  have hp (s : S.Solution) : spin s a * spin s d ≤ 1 := by
    linarith only [hi s,sq_nonneg (spin s a * spin s d - 1)]
  have hn (s : S.Solution) : -1 ≤ spin s a * spin s d := by
    linarith only [hi s,sq_nonneg (spin s a * spin s d + 1)]
  have h₁ : coefficient S a d ≤ 𝔼 _s : S.Solution, (1:ℝ) :=
    Finset.expect_le_expect fun s _ => hp s
  have h₂ : (𝔼 _s : S.Solution, (-1:ℝ)) ≤ coefficient S a d :=
    Finset.expect_le_expect fun s _ => hn s
  rw [Fintype.expect_const] at h₁ h₂
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

theorem coefficient_free [Nonempty S.Solution] (ha : ¬active S a) (hd : d ≠ a) :
    coefficient S a d = if d = mate P a then -1 else 0 := by
  split
  · next h =>
    subst d
    simp only [coefficient,spin_mate _ ha,mul_neg,← sq,spin_sq,Fintype.expect_const]
  exact off_zero ha (fun h => ‹d ≠ mate P a› (((leaf_eq P a d).mp h).resolve_left hd))

theorem coefficient_one (hx : Fintype.card S.Used ≤ 1) (hd : d ≠ a) (h : d ≠ mate P a) :
    coefficient S a d = 0 := by
  have hn : (diagram P).piece (leaf d) ≠ (diagram P).piece (leaf a) :=
    fun he => h (((leaf_eq P _ _).mp he).resolve_left hd)
  by_cases ha : active S a
  · rw [coefficient_symm]
    refine off_zero (fun h => hn ?_) (Ne.symm hn)
    have : Subsingleton S.Used := Fintype.card_le_one_iff_subsingleton.mp hx
    exact congrArg Subtype.val (Subsingleton.elim (⟨_,h⟩ : S.Used) ⟨_,ha⟩)
  exact off_zero ha hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score
end

/-! Compare the second colour factorial with the actual number of
common field pairs for a given choice of marked segments. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score

open StatisticalMechanics
open Susceptibility.Average (Rotor)
open Pair Pair.Tape
open scoped Classical BigOperators

set_option synthInstance.maxSize 1024

variable {V E : Type} {R : Rotor V E} {n : E ⊕ V → ℕ} {P Q : Stitch (At R n)}
  {S : Pin (diagram P)} {T : Pin (diagram Q)}

variable [Fintype V] [Fintype E]

variable [DecidableEq V]

def pairs (S : Pin (diagram P)) (T : Pin (diagram Q)) :=
  𝔼 s : S.Solution, 𝔼 u : T.Solution,
    second (Fintype.card (End n)) (value s.val u.val)

omit [Fintype E] in
theorem off_diagonal (s : S.Solution) (u : T.Solution) :
    2 * second (Fintype.card (End n)) (value s.val u.val) =
      ∑ a : End n, ∑ d : End n, if d = a then 0 else
        (spin s a * spin s d) * (spin u a * spin u d) := by
  let f (a : End n) := spin s a * spin u a
  have he (a d : End n) :
      (if d = a then 0 else (spin s a * spin s d) * (spin u a * spin u d)) =
      f a * f d - if d = a then 1 else 0 := by
    split
    · next h =>
      subst d
      rw [← sq,show f a ^ 2 = 1 by unfold f; rw [mul_pow,spin_sq,spin_sq,one_mul],sub_self]
    unfold f
    ring
  simp_rw [he,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one,← Finset.sum_mul]
  change 2 * second _ (∑ a, f a) = _
  unfold second
  ring

theorem expand_pairs (S : Pin (diagram P)) (T : Pin (diagram Q)) :
    2 * pairs S T =
    ∑ a : End n, ∑ d : End n, if d = a then 0 else
      coefficient S a d * coefficient T a d := by
  simp only [pairs,Finset.mul_expect,off_diagonal,Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  by_cases he : d = a
  · simp [he]
  simp only [he,ite_false,coefficient,← Finset.mul_expect,← Finset.expect_mul]

theorem exclude_unused [Nonempty T.Solution] {a : End n} (ht : ¬active T a) :
    (∑ d : End n, if d = a then 0 else coefficient S a d * coefficient T a d) =
      -coefficient S a (mate Q a) := by
  rw [Finset.sum_eq_single_of_mem (mate Q a) (Finset.mem_univ _)]
  · rw [ite_eq_right (mate_ne Q a),coefficient_free ht (mate_ne Q a),ite_eq_left rfl,
      mul_neg_one]
  intro d _ hd
  by_cases ha : d = a
  · exact ite_eq_left ha
  rw [ite_eq_right ha,coefficient_free ht ha,ite_eq_right hd,mul_zero]

theorem pair_single [Nonempty S.Solution] [Nonempty T.Solution]
    (hs : Fintype.card S.Used ≤ 1) (ht : Fintype.card T.Used ≤ 1) :
    pairs S T ≤ common P Q := by
  rw [← mul_le_mul_iff_right₀ zero_lt_two,expand_pairs,common,mul_div_cancel₀ _ two_ne_zero]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_eq_single_of_mem (mate P a) (Finset.mem_univ _)]
  · rw [ite_eq_right (mate_ne P a)]
    split
    · have h₁ := coefficient_sq (S := S) (a := a) (d := mate P a)
      have h₂ := coefficient_sq (S := T) (a := a) (d := mate P a)
      linarith only [h₁,h₂,sq_nonneg (coefficient S a (mate P a) -
        coefficient T a (mate P a))]
    rw [coefficient_one ht (mate_ne P a) ‹_›,mul_zero]
  intro d _ hd
  split
  · rfl
  rw [coefficient_one hs ‹_› hd,zero_mul]

def contact (S : Pin (diagram P)) (Q : Stitch (At R n)) :=
  ∑ a : End n, if active S a ∧ active S (mate Q a) then (1:ℝ) else 0

theorem pair_contact [Nonempty S.Solution] [Nonempty T.Solution]
    (ht : ∀ a, ¬active T a) : common P Q ≤ pairs S T + contact S Q := by
  suffices 2 * common P Q ≤ 2 * pairs S T + 2 * contact S Q by linarith only [this]
  rw [expand_pairs,common,mul_div_cancel₀ _ two_ne_zero,contact,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [exclude_unused (ht a)]
  split
  · next he =>
    rw [← he]
    by_cases ha : active S a
    · have hd : active S (mate P a) := by
        unfold active
        rw [show (diagram P).piece (leaf (mate P a)) = (diagram P).piece (leaf a)
          from (leaf_eq P _ _).mpr (.inr rfl)]
        exact ha
      rw [ite_eq_left ⟨ha,hd⟩]
      have h := coefficient_sq (S := S) (a := a) (d := mate P a)
      linarith only [h,sq_nonneg (coefficient S a (mate P a) - 1)]
    rw [ite_eq_right (fun h => ha h.1),coefficient_free ha (mate_ne P a),ite_eq_left rfl]
    norm_num
  next he =>
    have hn : (diagram P).piece (leaf (mate Q a)) ≠ (diagram P).piece (leaf a) :=
      fun h => he (((leaf_eq P _ _).mp h).resolve_left (mate_ne Q a)).symm
    split
    · have h := coefficient_sq (S := S) (a := a) (d := mate Q a)
      linarith only [h,sq_nonneg (coefficient S a (mate Q a) - 1)]
    next h =>
      have hz : coefficient S a (mate Q a) = 0 := by
        by_cases ha : active S a
        · rw [coefficient_symm]
          exact off_zero (fun hd => h ⟨ha,hd⟩) (Ne.symm hn)
        exact off_zero ha hn
      rw [hz]
      norm_num

theorem pairs_comm (S : Pin (diagram P)) (T : Pin (diagram Q)) :
    pairs S T = pairs T S := by
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  rw [expand_pairs,expand_pairs]
  simp only [mul_comm]

theorem common_comm (P Q : Stitch (At R n)) : common P Q = common Q P := by
  simp only [common,eq_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score
end
