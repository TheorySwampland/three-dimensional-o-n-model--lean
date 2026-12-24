module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Colour

/-! Reversal of the loops. An imaginary rotation multiplies the weight of a loop by
the hyperbolic cosine of its flow -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {u v : E → I} {A a : E ⊕ I → ℝ}

/-- The flow of a loop. -/
def ringSum (a : E ⊕ I → ℝ) (l : Ring I E) : ℝ := loopSum (orient a) l

/-- The other orientation of an edge. -/
def opposite {K : Type*} (d : K × Bool) : K × Bool := (d.1,!d.2)

theorem opposite_opposite {K : Type*} (d : K × Bool) : opposite (opposite d) = d := by simp [opposite]

/-- The other orientation of a loop. -/
def backward (l : Ring I E) : Ring I E := ⟨l.1,fun i => opposite (l.2 (-i))⟩

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem backward_involutive : Function.Involutive (backward (I := I) (E := E)) := by
  rintro ⟨n,d⟩
  refine congrArg (Sigma.mk n) (funext fun i => ?_)
  exact (opposite_opposite _).trans (congrArg d (neg_neg i))

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem source_opposite (d : (E ⊕ I) × Bool) : source (head u) (tail v) (opposite d) =
    target (head u) (tail v) d := by
  rcases d with ⟨k,b⟩
  cases b <;> rfl

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem target_opposite (d : (E ⊕ I) × Bool) : target (head u) (tail v) (opposite d) =
    source (head u) (tail v) d := by
  rcases d with ⟨k,b⟩
  cases b <;> rfl

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem isClosed_backward (l : Ring I E) :
    IsClosed (source (head u) (tail v)) (target (head u) (tail v)) (backward l).2 ↔
      IsClosed (source (head u) (tail v)) (target (head u) (tail v)) l.2 := by
  rcases l with ⟨n,d⟩
  change (∀ i : Fin (n + 1), target (head u) (tail v) (opposite (d (-i))) =
    source (head u) (tail v) (opposite (d (-(i + 1))))) ↔
      ∀ i : Fin (n + 1), target (head u) (tail v) (d i) = source (head u) (tail v) (d (i + 1))
  simp only [source_opposite, target_opposite]
  constructor
  · intro h i
    have h1 := h (-(i + 1))
    rw [neg_neg, show -(-(i + 1) + 1) = i by rw [neg_add, neg_neg, add_neg_cancel_right]] at h1
    exact h1.symm
  · intro h i
    have h1 := h (-(i + 1))
    rw [show -(i + 1) + 1 = -i by rw [neg_add, neg_add_cancel_right]] at h1
    exact h1.symm

omit [Fintype I] [Fintype E] in
/-- On a closed loop the departures and the arrivals have the same counts. -/
theorem visits_backward {l : Ring I E}
    (hl : IsClosed (source (head u) (tail v)) (target (head u) (tail v)) l.2) :
    ringVisits u v (backward l) = ringVisits u v l := by
  rcases l with ⟨n,d⟩
  change ∑ i, unit (source (head u) (tail v) (opposite (d (-i)))) =
    ∑ i, unit (source (head u) (tail v) (d i))
  simp only [source_opposite, hl _]
  exact (Equiv.sum_comp (Equiv.neg (Fin (n + 1))) fun i => unit (source (head u) (tail v) (d (i + 1)))).trans
    (Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1))) fun i => unit (source (head u) (tail v) (d i)))

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem ringSum_backward (a : E ⊕ I → ℝ) (l : Ring I E) :
    ringSum a (backward l) = -ringSum a l := by
  rcases l with ⟨n,d⟩
  change ∑ i, orient a (opposite (d (-i))) = -∑ i, orient a (d i)
  have h (e : (E ⊕ I) × Bool) : orient a (opposite e) = -orient a e := by
    rcases e with ⟨k,b⟩
    cases b <;> simp [orient, opposite]
  simp only [h, Finset.sum_neg_distrib]
  exact congrArg _ (Equiv.sum_comp (Equiv.neg (Fin (n + 1))) fun i => orient a (d i))

omit [Fintype I] [Fintype E] [DecidableEq I] in
/-- The rotation multiplies the weight of a loop by the exponential of its flow. -/
theorem ringWeight_exp (A a : E ⊕ I → ℝ) (l : Ring I E) :
    ringWeight u v A a l = ringWeight u v A 0 l * ENNReal.ofReal (Real.exp (ringSum a l)) := by
  have hp : ∏ i, dart A a (l.2 i) = (∏ i, dart A 0 (l.2 i)) *
      ENNReal.ofReal (Real.exp (ringSum a l)) := by
    rw [ringSum, loopSum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [dart, orient]
  rw [ringWeight, ringWeight, loopWeight, loopWeight, hp]
  split_ifs
  · ring
  · rw [zero_mul]

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem ringWeight_backward (A : E ⊕ I → ℝ) (l : Ring I E) :
    ringWeight u v A 0 (backward l) = ringWeight u v A 0 l := by
  rcases l with ⟨n,d⟩
  have hp : ∏ i, dart A 0 (opposite (d (-i))) = ∏ i, dart A 0 (d i) := by
    refine Eq.trans ?_ (Equiv.prod_comp (Equiv.neg (Fin (n + 1))) fun i => dart A 0 (d i))
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [dart, share, orient, opposite]
  have hc := isClosed_backward (u := u) (v := v) (⟨n,d⟩ : Ring I E)
  by_cases h : IsClosed (source (head u) (tail v)) (target (head u) (tail v)) d
  · refine (ite_eq_left (hc.mpr h)).trans (Eq.trans ?_ (ite_eq_left h).symm)
    exact congrArg (· * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) hp
  · exact (ite_eq_right fun h' => h (hc.mp h')).trans (ite_eq_right h).symm

/-- The even part of the weight. -/
def evenWeight (u v : E → I) (A a : E ⊕ I → ℝ) (l : Ring I E) : ℝ≥0∞ :=
  ringWeight u v A 0 l * ENNReal.ofReal (Real.cosh (ringSum a l))

omit [Fintype I] [Fintype E] in
theorem step_even (A a : E ⊕ I → ℝ) (F : (Option I → ℕ) → ℝ≥0∞) :
    step (ringVisits u v) (ringWeight u v A a) F = step (ringVisits u v) (evenWeight u v A a) F := by
  funext m
  let g (r : ℝ) (l : Ring I E) : ℝ≥0∞ := ringWeight u v A 0 l *
    ENNReal.ofReal (Real.exp (r * ringSum a l)) * F (m + ringVisits u v l)
  have h1 : ∑' l, g 1 l = ∑' l, g (-1) l := by
    rw [← (backward_involutive (I := I) (E := E)).toPerm.tsum_eq]
    refine tsum_congr fun l => ?_
    by_cases hl : IsClosed (source (head u) (tail v)) (target (head u) (tail v)) l.2
    · change ringWeight u v A 0 (backward l) * ENNReal.ofReal (Real.exp (1 * ringSum a (backward l))) *
        F (m + ringVisits u v (backward l)) = _
      rw [ringWeight_backward, visits_backward hl, ringSum_backward]
      simp [g]
    · have h0 : ringWeight u v A 0 l = 0 := ite_eq_right hl
      change ringWeight u v A 0 (backward l) * _ * _ = _
      rw [ringWeight_backward]
      simp [g, h0]
  have h2 : step (ringVisits u v) (ringWeight u v A a) F m = ∑' l, g 1 l :=
    tsum_congr fun l => by simp only [g, one_mul, ringWeight_exp A a l]
  have h3 : step (ringVisits u v) (evenWeight u v A a) F m =
      2⁻¹ * (∑' l, g 1 l + ∑' l, g (-1) l) := by
    rw [← tsum_add, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun l => ?_
    have hc : ENNReal.ofReal (Real.cosh (ringSum a l)) = 2⁻¹ *
        (ENNReal.ofReal (Real.exp (1 * ringSum a l)) + ENNReal.ofReal (Real.exp (-1 * ringSum a l))) := by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, Real.cosh_eq, div_eq_inv_mul,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat,
        one_mul, neg_one_mul]
    simp only [evenWeight, g, hc]
    ring
  rw [h2, h3, ← h1, ← two_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

omit [Fintype I] [Fintype E] in
/-- Only the even part of the weight enters the gas. -/
theorem gas_even (A a : E ⊕ I → ℝ) (ρ : Ring I E → ℝ≥0∞) (F : (Option I → ℕ) → ℝ≥0∞) :
    gas u v (ringWeight u v A a + ρ) F = gas u v (evenWeight u v A a + ρ) F := by
  have h : step (ringVisits u v) (ringWeight u v A a + ρ) =
      step (ringVisits u v) (evenWeight u v A a + ρ) :=
    funext fun F => by rw [step_weight_add, step_weight_add, step_even]
  simp only [gas, soup, h]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
