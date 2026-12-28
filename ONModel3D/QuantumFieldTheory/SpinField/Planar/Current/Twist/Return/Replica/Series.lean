module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Replica.Walk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Half

/-! During the removal of a path, the remaining degree includes
every external half-edge. Charge balance makes its value even. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Replica

open StatisticalMechanics PhaseDiagram Susceptibility.Average
open Current.Field.Pair.Tape (Half At Bits place pointing local_flux accepts copies copies_nonneg)
open Current.Field.Trail (Weight Radius cut cut_apply full)
open XY.Current.Label (sign)
open Rotor (extend)
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

def visits (n : E ⊕ V → ℕ) (C : V → ℤ) (x : V) : ℕ :=
  (Fintype.card (At R n x) + (C x).toNat) / 2

theorem even (n : E ⊕ V → ℕ) (C : V → ℤ) (hc : 0 ≤ C) (ha : copies R n C ≠ 0) (x : V) :
    Fintype.card (At R n x) + (C x).toNat = 2 * visits R n C x := by
  obtain ⟨a,he⟩ : ∃ a : Bits n, accepts R C a := by
    by_contra! hh
    exact ha (Finset.sum_eq_zero (fun a _ => ite_eq_right (hh a)))
  let d (t : At R n x) : ℕ := if pointing R a x t then 0 else 1
  have hh : ∑ t, (1 - sign (pointing R a x t)) = ∑ t, 2 * (d t : ℤ) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [d,sign]
    split <;> norm_num
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,local_flux,
    ← Finset.mul_sum] at hh
  have hx := he x
  have hp : 0 ≤ C x := hc x
  unfold visits
  omega

theorem radius_product (n : E ⊕ V → ℕ) (q : V → ℝ) :
    (∏ t : Half n, Real.sqrt (extend q (place R t))) =
      ∏ x : V, Real.sqrt (q x) ^ Fintype.card (At R n x) := by
  have hv (y : Option V) :
      (∏ t : Half n with place R t = y, Real.sqrt (extend q (place R t))) =
        Real.sqrt (extend q y) ^ (Finset.univ.filter (fun t : Half n => place R t = y)).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun t ht => ?_
    rw [(Finset.mem_filter.mp ht).2]
  rw [← Finset.prod_fiberwise Finset.univ (place R),Fintype.prod_option,hv,
    Rotor.extend_none,Real.sqrt_one,one_pow,one_mul]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [hv,Fintype.card_subtype]
  rfl

theorem amplitude (n : E ⊕ V → ℕ) (C : V → ℤ) (hc : 0 ≤ C) (ha : copies R n C ≠ 0)
    (q : Radius V) :
    (∏ t : Half n, Real.sqrt (extend q.val (place R t))) *
        (∏ x, Real.sqrt (q.val x) ^ (C x).toNat) = monomial (visits R n C) q := by
  rw [radius_product,← Finset.prod_mul_distrib,monomial_apply,XY.Current.ratePower]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← pow_add,even R n C hc ha x,pow_mul,Real.sq_sqrt (q.property.1 x)]

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem rate_factor (e : E ⊕ V) (q : V → ℝ) :
    (R.weaken q).rate e / 2 = R.rate e / 2 *
      (∏ b, Real.sqrt (extend q (Current.Field.Pair.Tape.endpoint R e b))) := by
  rw [Fintype.prod_bool]
  cases e with
  | inl e =>
    change R.J e * Real.sqrt (q (R.u e)) * Real.sqrt (q (R.v e)) / 2 =
      R.J e / 2 * (Real.sqrt (q (R.u e)) * Real.sqrt (q (R.v e)))
    ring
  | inr x =>
    change R.f x * Real.sqrt (q x) / 2 = R.f x / 2 * (Real.sqrt (q x) * Real.sqrt 1)
    rw [Real.sqrt_one]
    ring

omit [DecidableEq V] in
theorem weight_factor (n : E ⊕ V → ℕ) (q : V → ℝ) :
    XY.Current.weight (fun e => (R.weaken q).rate e / 2) n =
      XY.Current.weight (fun e => R.rate e / 2) n *
        (∏ t : Half n, Real.sqrt (extend q (place R t))) := by
  rw [XY.Current.weight,XY.Current.weight,Fintype.prod_prod_type,Fintype.prod_sigma,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [rate_factor,mul_pow]
  simp only [place,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

/-! Expand a shared terminal into its two independent orientation
counts at fixed physical bond multiplicities. All weights in this
file have both vacuum normalization factors restored. -/

open FixedCenter.Large.Plane (charge)

open Current.Field.Pair

def baseWeight (n : E ⊕ V → ℕ) := XY.Current.weight (fun e => R.rate e / 2) n

omit [DecidableEq V] in
theorem baseWeight_nonneg (n : E ⊕ V → ℕ) : 0 ≤ baseWeight R n :=
  XY.Current.weight_nonneg (fun _ => div_nonneg (R.rate_nonneg _) zero_le_two) _

omit [DecidableEq V] in
theorem restore (n : E ⊕ V → ℕ) (q : V → ℝ) :
    R.Z q ^ 2 * Tape.weight (R.weaken q) n = baseWeight (R.weaken q) n := by
  rw [Rotor.Z,R.vacuum_relative,Tape.weight,Tape.atom,sq]
  exact mul_div_cancel₀ _ (mul_ne_zero (XY.partition_pos _ _ _).ne' (XY.partition_pos _ _ _).ne')

omit [DecidableEq V] in
theorem restore_one (n : E ⊕ V → ℕ) : R.Z 1 ^ 2 * Tape.weight R n = baseWeight R n := by
  simpa only [Rotor.weaken_one] using restore R n 1

theorem copies_weaken (n : E ⊕ V → ℕ) (P : V → ℤ) (q : V → ℝ) :
    copies (R.weaken q) n P = copies R n P := rfl

def amount (n : E ⊕ V → ℕ) (A B Q : V → ℤ) :=
  baseWeight R n * (copies R n (A-B) * copies R n (A+B+(Q+Q)))

theorem amount_nonneg (n : E ⊕ V → ℕ) (A B Q : V → ℤ) :
    0 ≤ amount R n A B Q :=
  mul_nonneg (baseWeight_nonneg _ _) (mul_nonneg (copies_nonneg _ _ _) (copies_nonneg _ _ _))

def pieces (A B : V → ℤ) (n : E ⊕ V → ℕ) : Family V := fun Q =>
  amount R n A B Q • monomial (visits R n (A-B))

theorem pieces_apply (A B : V → ℤ) (n : E ⊕ V → ℕ) (Q : V → ℤ) (q : Radius V) :
    pieces R A B n Q q = amount R n A B Q * monomial (visits R n (A-B)) q := rfl

theorem pieces_nonneg (A B : V → ℤ) (n : E ⊕ V → ℕ) : 0 ≤ pieces R A B n :=
  fun _ _ => mul_nonneg (amount_nonneg _ _ _ _ _) (monomial_nonneg _ _)

theorem pointwise (A B : V → ℤ) (h : B ≤ A) (Q : V → ℤ) (q : Radius V) :
    HasSum (fun n => pieces R A B n Q q) (joint R A B Q q) := by
  have hs := ((Tape.replica (R.weaken q.val) (A+Q) (-(B+Q))).mul_left (R.Z q.val ^ 2)).mul_left
    (remaining A B q)
  have hn : (R.weaken q.val).read (XY.Current.integerCharge (-(B+Q))) =
      (R.weaken q.val).read (mark (B+Q)) := read_neg _ _
  rw [hn] at hs
  have hv : joint R A B Q q = remaining A B q * (R.Z q.val ^ 2 *
      ((R.weaken q.val).read (mark (A+Q)) * (R.weaken q.val).read (mark (B+Q)))) := by
    change remaining A B q * (unnormalized R (A+Q) q.val * unnormalized R (B+Q) q.val) = _
    rw [unnormalized_eq,unnormalized_eq]
    ring
  rw [hv]
  refine hs.congr_fun fun n => ?_
  rw [← mul_assoc (R.Z q.val ^ 2),restore,baseWeight,weight_factor,
    show A+Q + -(B+Q) = A-B by abel,show A+Q - -(B+Q) = A+B+(Q+Q) by abel,
    copies_weaken,copies_weaken,pieces_apply,amount,baseWeight]
  by_cases hn : copies R n (A-B) = 0
  · rw [hn]
    ring
  have he := amplitude R n (A-B) (sub_nonneg.mpr h) hn q
  change _ * remaining A B q = _ at he
  rw [← he]
  ring

theorem pieces_sum (A B : V → ℤ) (h : B ≤ A) :
    HasSum (pieces R A B) (joint R A B) := by
  refine Pi.hasSum.mpr fun Q => ?_
  have hw : Summable (fun n => pieces R A B n Q) := by
    refine Summable.of_norm_bounded (pointwise R A B h Q full).summable fun n => ?_
    rw [pieces_apply,monomial_full,mul_one]
    refine (ContinuousMap.norm_le _ (amount_nonneg R n A B Q)).mpr fun q => ?_
    have hn : 0 ≤ pieces R A B n Q q := pieces_nonneg R A B n Q q
    rw [Real.norm_eq_abs,abs_of_nonneg hn,pieces_apply]
    exact mul_le_of_le_one_right (amount_nonneg _ _ _ _ _) (monomial_le _ _)
  suffices he : (∑' n, pieces R A B n Q) = joint R A B Q by
    exact he ▸ hw.hasSum
  ext q
  have hu : HasSum (fun n => pieces R A B n Q q) ((∑' n, pieces R A B n Q) q) := by
    have ht := (continuous_eval_const q).continuousAt.tendsto.comp hw.hasSum
    simpa only [HasSum,Function.comp_def,ContinuousMap.sum_apply] using ht
  exact hu.unique (pointwise R A B h Q q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Replica
end
