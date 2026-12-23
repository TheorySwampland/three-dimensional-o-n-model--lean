module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Kernel

/-! Count the legs of a source with single and double sites. Removing one leg at a given site either deletes a single leg or leaves the other half of a double one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory
open scoped ENNReal
variable {I : Type} [Fintype I] [DecidableEq I] {a ψ : I → ℝ≥0∞}
  {F G : (I → ℕ) → ℝ≥0∞} {α β m : ℕ}

/-- Sum over the positions of k single legs. -/
def lab (a : I → ℝ≥0∞) : ℕ → ((I → ℕ) → ℝ≥0∞) → ℝ≥0∞
  | 0, F => F 0
  | k+1, F => ∑ i, a i * lab a k (fun p => F (p + Pi.single i 1))

/-- Sum over the positions of k double legs. -/
def dbl (ψ : I → ℝ≥0∞) : ℕ → ((I → ℕ) → ℝ≥0∞) → ℝ≥0∞
  | 0, F => F 0
  | k+1, F => ∑ i, ψ i * dbl ψ k (fun p => F (p + Occupation.double i))

/-- α single legs in a and m double legs in ψ. -/
def tally (a ψ : I → ℝ≥0∞) (α m : ℕ) (F : (I → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  lab a α fun u => dbl ψ m fun v => F (u+v)

theorem lab_add (F G : (I → ℕ) → ℝ≥0∞) :
    lab a α (fun p => F p + G p) = lab a α F + lab a α G := by
  induction α generalizing F G with
  | zero => rfl
  | succ α ih => simp only [lab,ih,mul_add,Finset.sum_add_distrib]

theorem lab_mul (c : ℝ≥0∞) (F : (I → ℕ) → ℝ≥0∞) :
    lab a α (fun p => c * F p) = c * lab a α F := by
  induction α generalizing F with
  | zero => rfl
  | succ α ih => simp only [lab,ih,Finset.mul_sum,mul_left_comm]

theorem dbl_add (F G : (I → ℕ) → ℝ≥0∞) :
    dbl ψ m (fun p => F p + G p) = dbl ψ m F + dbl ψ m G := by
  induction m generalizing F G with
  | zero => rfl
  | succ α ih => simp only [dbl,ih,mul_add,Finset.sum_add_distrib]

theorem dbl_mul (c : ℝ≥0∞) (F : (I → ℕ) → ℝ≥0∞) :
    dbl ψ m (fun p => c * F p) = c * dbl ψ m F := by
  induction m generalizing F with
  | zero => rfl
  | succ α ih => simp only [dbl,ih,Finset.mul_sum,mul_left_comm]

theorem tally_mul (c : ℝ≥0∞) (F : (I → ℕ) → ℝ≥0∞) :
    tally a ψ α m (fun p => c * F p) = c * tally a ψ α m F := by
  simp only [tally,dbl_mul,lab_mul]

omit [Fintype I] in
theorem split_leg (u s : I → ℕ) (F : (I → ℕ) → ℝ≥0∞) (b : I) :
    ((u + s : I → ℕ) b : ℝ≥0∞) * F (u + s - Pi.single b 1) =
      (u b : ℝ≥0∞) * F (u - Pi.single b 1 + s) + (s b : ℝ≥0∞) * F (u + (s - Pi.single b 1)) := by
  have hu : (u b : ℝ≥0∞) * F (u + s - Pi.single b 1) = u b * F (u - Pi.single b 1 + s) := by
    by_cases h : u b = 0
    · rw [h,Nat.cast_zero,zero_mul,zero_mul]
    · congr 2
      funext j
      by_cases hj : j = b
      · subst j
        simp only [Pi.sub_apply,Pi.add_apply,Pi.single_eq_same]
        omega
      · simp [Pi.single_eq_of_ne hj]
  have hs : (s b : ℝ≥0∞) * F (u + s - Pi.single b 1) = s b * F (u + (s - Pi.single b 1)) := by
    by_cases h : s b = 0
    · rw [h,Nat.cast_zero,zero_mul,zero_mul]
    · congr 2
      funext j
      by_cases hj : j = b
      · subst j
        simp only [Pi.sub_apply,Pi.add_apply,Pi.single_eq_same]
        omega
      · simp [Pi.single_eq_of_ne hj]
  rw [Pi.add_apply,Nat.cast_add,add_mul,hu,hs]

theorem lab_choose (b : I) (F : (I → ℕ) → ℝ≥0∞) :
    lab a α (fun u => (u b : ℝ≥0∞) * F (u - Pi.single b 1)) =
      α * (a b * lab a (α-1) F) := by
  induction α generalizing F with
  | zero => simp [lab]
  | succ α ih =>
    have hz (i : I) (u : I → ℕ) : ((Pi.single i 1 : I → ℕ) b : ℝ≥0∞) *
        F (u + (Pi.single i 1 - Pi.single b 1)) = (if i = b then 1 else 0) * F u := by
      by_cases hi : i = b
      · subst i; simp
      · simp [hi]
    have hh (i : I) : lab a α (fun u => ((u + Pi.single i 1 : I → ℕ) b : ℝ≥0∞) *
        F (u + Pi.single i 1 - Pi.single b 1)) =
          α * (a b * lab a (α-1) fun p => F (p + Pi.single i 1)) +
            (if i = b then 1 else 0) * lab a α F := by
      simp only [split_leg _ (Pi.single i 1),hz,lab_add,lab_mul]
      rw [← ih]
    simp only [lab,hh,mul_add,Finset.sum_add_distrib]
    rw [Finset.sum_eq_single_of_mem (f := fun i => a i * ((if i = b then 1 else 0) * lab a α F))
      b (Finset.mem_univ b) fun i _ hi => by rw [ite_eq_right hi,zero_mul,mul_zero],
      ite_eq_left rfl,one_mul,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    congr 1
    cases α with
    | zero => simp
    | succ α =>
      rw [Nat.add_sub_cancel,lab,Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ac_rfl

theorem dbl_choose (b : I) (F : (I → ℕ) → ℝ≥0∞) :
    dbl ψ m (fun u => (u b : ℝ≥0∞) * F (u - Pi.single b 1)) =
      2 * m * (ψ b * dbl ψ (m-1) fun u => F (u + Pi.single b 1)) := by
  induction m generalizing F with
  | zero => simp [dbl]
  | succ m ih =>
    have hz (i : I) (u : I → ℕ) : ((Occupation.double i : I → ℕ) b : ℝ≥0∞) *
        F (u + (Occupation.double i - Pi.single b 1)) =
          (if i = b then 2 else 0) * F (u + Pi.single b 1) := by
      by_cases hi : i = b
      · subst i
        have hd : Occupation.double b - Pi.single b 1 = (Pi.single b 1 : I → ℕ) := add_tsub_cancel_right _ _
        rw [ite_eq_left rfl,hd]
        simp [Occupation.double,Occupation.unit,one_add_one_eq_two]
      · simp [hi,Occupation.double,Occupation.unit]
    have hh (i : I) : dbl ψ m (fun u => ((u + Occupation.double i : I → ℕ) b : ℝ≥0∞) *
        F (u + Occupation.double i - Pi.single b 1)) =
          2 * m * (ψ b * dbl ψ (m-1) fun p => F (p + Occupation.double i + Pi.single b 1)) +
            (if i = b then 2 else 0) * dbl ψ m fun u => F (u + Pi.single b 1) := by
      simp only [split_leg _ (Occupation.double i),hz,dbl_add,dbl_mul]
      rw [ih fun p => F (p + Occupation.double i)]
      simp only [add_right_comm _ (Pi.single b 1) (Occupation.double i)]
    simp only [dbl,hh,mul_add,Finset.sum_add_distrib]
    have hs (D : ℝ≥0∞) : (∑ i, ψ i * ((if i = b then 2 else 0) * D)) = ψ b * (2 * D) := by
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun i _ hi => by
        rw [ite_eq_right hi,zero_mul,mul_zero],ite_eq_left rfl]
    rw [hs,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_mul,
      mul_left_comm 2 (ψ b)]
    congr 1
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel,dbl,Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ac_rfl

/-- Remove one leg at b from the source. -/
theorem tally_choose (b : I) (F : (I → ℕ) → ℝ≥0∞) :
    tally a ψ α m (fun p => (p b : ℝ≥0∞) * F (p - Pi.single b 1)) =
      α * (a b * tally a ψ (α-1) m F) +
      2 * m * (ψ b * tally a ψ α (m-1) fun p => F (p + Pi.single b 1)) := by
  unfold tally
  simp only [split_leg _ _ F b,dbl_add,dbl_mul,lab_add]
  congr 1
  · exact lab_choose b fun u => dbl ψ m fun v => F (u+v)
  · simp only [fun u : I → ℕ => dbl_choose (ψ := ψ) (m := m) b fun v => F (u+v),lab_mul,add_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
