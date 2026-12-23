module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Follow

/-! The leg in the first window closes either in one of the windows of the opposite sign or on a prescribed leg. This is the disclosure identity after the sums over positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed

open MeasureTheory Sector
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
  {q r : I → ℝ} {f : I → ℝ} {l A B : List (I → ℝ)} {p n : I → ℕ} {F G : (I → ℕ) → ℝ}

theorem legs_add (l : List (I → ℝ)) (F G : (I → ℕ) → ℝ) :
    legs l (fun p => F p + G p) = legs l F + legs l G := by
  induction l generalizing F G with
  | nil => rfl
  | cons f l ih => simp only [legs,ih,mul_add,Finset.sum_add_distrib]

theorem legs_mul (l : List (I → ℝ)) (c : ℝ) (F : (I → ℕ) → ℝ) :
    legs l (fun p => c * F p) = c * legs l F := by
  induction l generalizing F with
  | nil => rfl
  | cons f l ih => simp only [legs,ih,Finset.mul_sum,mul_left_comm c]

theorem legs_sum {K : Type*} (T : Finset K) (l : List (I → ℝ)) (F : K → (I → ℕ) → ℝ) :
    legs l (fun p => ∑ i ∈ T, F i p) = ∑ i ∈ T, legs l (F i) := by
  induction l generalizing F with
  | nil => rfl
  | cons f l ih =>
    simp only [legs,ih,Finset.mul_sum]
    exact Finset.sum_comm

theorem legs_integral {T : Type*} [MeasurableSpace T] {μ : Measure T} (l : List (I → ℝ))
    {F : (I → ℕ) → T → ℝ} (h : ∀ p, Integrable (F p) μ) :
    Integrable (fun t => legs l (fun p => F p t)) μ ∧
      legs l (fun p => ∫ t, F p t ∂μ) = ∫ t, legs l (fun p => F p t) ∂μ := by
  induction l generalizing F with
  | nil => exact ⟨h 0,rfl⟩
  | cons f l ih =>
    have hi (i : I) := ih (F := fun p => F (p + Pi.single i 1)) fun _ => h _
    refine ⟨integrable_finsetSum _ fun i _ => (hi i).1.const_mul _,?_⟩
    simp only [legs]
    rw [integral_finsetSum _ fun i _ => (hi i).1.const_mul _]
    exact Finset.sum_congr rfl fun i _ => by rw [(hi i).2,integral_const_mul]

omit [Fintype I] in
private theorem shift (v : I → ℕ) (F : (I → ℕ) → ℝ) (b i : I) :
    ((v + Pi.single i 1 : I → ℕ) b : ℝ) * F (v + Pi.single i 1 - Pi.single b 1) =
      (v b : ℝ) * F (v - Pi.single b 1 + Pi.single i 1) + (if i = b then 1 else 0) * F v := by
  by_cases hv : v b = 0
  · by_cases hi : i = b
    · subst i
      simp [hv]
    · simp [hv,hi,Ne.symm hi]
  have hs : Pi.single b 1 ≤ v := fun j => by
    by_cases hj : j = b
    · subst j; simpa using Nat.one_le_iff_ne_zero.mpr hv
    · simp [hj]
  rw [tsub_add_eq_add_tsub hs]
  by_cases hi : i = b
  · subst i
    simp only [Pi.add_apply,Pi.single_eq_same,Nat.cast_add,Nat.cast_one,add_tsub_cancel_right,
      ite_true,one_mul,add_mul]
  · simp [hi,Ne.symm hi]

/-- Choosing a leg at b among the windows removes the window that contains it. -/
theorem legs_choose (l : List (I → ℝ)) (b : I) (F : (I → ℕ) → ℝ) :
    legs l (fun v => (v b : ℝ) * F (v - Pi.single b 1)) =
      ∑ j ∈ Finset.range l.length, l.getD j 0 b * legs (l.eraseIdx j) F := by
  induction l generalizing F with
  | nil => simp [legs]
  | cons f l ih =>
    simp only [legs,shift,legs_add,legs_mul,mul_add,Finset.sum_add_distrib]
    rw [List.length_cons,Finset.sum_range_succ']
    congr 1
    · simp only [fun i => ih (fun p => F (p + Pi.single i 1)),Finset.mul_sum,
        List.getD_cons_succ,List.eraseIdx_cons_succ,legs]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_left_comm ..
    · simp

private theorem split_leg (B : List (I → ℝ)) (n : I → ℕ) (b : I) (F : (I → ℕ) → ℝ) :
    legs B (fun v => ((v+n) b : ℝ) * F (v + n - Pi.single b 1)) =
      (∑ j ∈ Finset.range B.length, B.getD j 0 b *
        legs (B.eraseIdx j) (fun v => F (v+n))) +
      (n b : ℝ) * legs B (fun v => F (v + (n - Pi.single b 1))) := by
  rw [← legs_choose B b (fun v => F (v+n)),← legs_mul,← legs_add]
  refine congrArg (legs B) (funext fun v => ?_)
  rw [Pi.add_apply,Nat.cast_add,add_mul]
  congr 1
  · by_cases hv : v b = 0
    · simp [hv]
    rw [tsub_add_eq_add_tsub fun j => by
      by_cases hj : j = b
      · subst j; simpa using Nat.one_le_iff_ne_zero.mpr hv
      · simp [hj]]
  · by_cases hn : n b = 0
    · simp [hn]
    rw [add_tsub_assoc_of_le fun j => by
      by_cases hj : j = b
      · subst j; simpa using Nat.one_le_iff_ne_zero.mpr hn
      · simp [hj]]

theorem signed_integral (hq : 0 ≤ q) (i b : I) (X Y : List (I → ℝ)) (P N : I → ℕ) :
    (∫ t, signed g X Y P N (t 0) ∂Marked.law g q i b) =
      legs X fun u => legs Y fun v =>
        ∫ t, residual g (t 0) (u+P) (v+N) ∂Marked.law g q i b := by
  let F (u v : I → ℕ) (t : History I) := residual g (t 0) (u+P) (v+N)
  have hh (u : I → ℕ) := legs_integral Y (F := F u) (μ := Marked.law g q i b)
    fun v => integrable_end g hq i b (continuous_residual g (u+P) (v+N))
  have ht := legs_integral X (F := fun u t => legs Y (fun v => F u v t)) fun u => (hh u).1
  exact ht.2.symm.trans (congrArg (legs X) (funext fun u => (hh u).2.symm))

/-- The leg in the window f is followed to every possible closing point b. -/
theorem signed_follow (hq : 0 ≤ q) (f : I → ℝ) (A B : List (I → ℝ)) (p n : I → ℕ) :
    signed g (f :: A) B p n q = ∑ i, f i * ∑ b,
      ((∑ j ∈ Finset.range B.length, B.getD j 0 b *
          ∫ t, signed g A (B.eraseIdx j) p n (t 0) ∂Marked.law g q i b) +
        (n b : ℝ) * ∫ t, signed g A B p (n - Pi.single b 1) (t 0) ∂Marked.law g q i b) := by
  have hs := signed_integral g hq
  refine Finset.sum_congr rfl fun i _ => congrArg (f i * ·) ?_
  let K (b : I) (u N : I → ℕ) := ∫ t, residual g (t 0) (u+p) N ∂Marked.law g q i b
  have he (u : I → ℕ) : legs B (fun v => residual g q (u + Pi.single i 1 + p) (v+n)) =
      ∑ b, ((∑ j ∈ Finset.range B.length, B.getD j 0 b *
          legs (B.eraseIdx j) (fun v => K b u (v+n))) +
        (n b : ℝ) * legs B (fun v => K b u (v + (n - Pi.single b 1)))) := by
    have hv (v : I → ℕ) : residual g q (u + Pi.single i 1 + p) (v+n) =
        ∑ b, ((v+n : I → ℕ) b : ℝ) * K b u (v + n - Pi.single b 1) := by
      rw [add_right_comm,extract g hq]
    simp only [hv]
    rw [legs_sum]
    exact Finset.sum_congr rfl fun b _ => split_leg B n b (K b u)
  simp only [he]
  rw [legs_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [legs_add,legs_sum,legs_mul,hs]
  refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
  rw [legs_mul,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed
end
