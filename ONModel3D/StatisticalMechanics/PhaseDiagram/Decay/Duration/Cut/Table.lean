module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut.Value
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut.Order
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Power

/-! Alternating cuts of the first arm, reconnect/transverse.md and
summable/duration.md (3). Along the arm the cuts carry in turn a negative and a
positive double label. The resulting open chains are one part of a planar table,
and all other parts are nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut

open MeasureTheory
open scoped ENNReal NNReal
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open MvPolynomial (X C pderiv)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)
  {q r : I → ℝ} {F : Reading I}

omit [DecidableEq I] in
/-- The negative window with weight `W`. -/
def outer (W : I → ℝ≥0) : Poly I := ∑ y, C (W y) * X (Sum.inr y)

omit [DecidableEq I] in
/-- The weighted sum of the positive double labels. -/
def plus (a : I → ℝ≥0) : Poly I := ∑ x, C (a x) * (X (Sum.inl x) * X (Sum.inl x))

omit [DecidableEq I] in
/-- The weighted sum of the negative double labels. -/
def minus (a : I → ℝ≥0) : Poly I := ∑ y, C (a y) * (X (Sum.inr y) * X (Sum.inr y))

omit [DecidableEq I] in
theorem outer_mul (W : I → ℝ≥0) (R : Poly I) :
    outer W * R = ∑ y, C (W y) * (X (Sum.inr y) * R) := by
  rw [outer, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _

omit [DecidableEq I] in
theorem plus_mul (a : I → ℝ≥0) (R : Poly I) :
    plus a * R = ∑ x, C (a x) * (X (Sum.inl x) * (X (Sum.inl x) * R)) := by
  rw [plus, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

omit [DecidableEq I] in
theorem minus_mul (a : I → ℝ≥0) (R : Poly I) :
    minus a * R = ∑ y, C (a y) * (X (Sum.inr y) * (X (Sum.inr y) * R)) := by
  rw [minus, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The real weight of a window. -/
abbrev weight (W : I → ℝ≥0) : I → ℝ := fun y => (W y : ℝ)

omit [DecidableEq I] in
theorem value_sum {α : Type*} (S : Finset α) (f : α → Poly I) (q : I → ℝ) :
    value g (∑ i ∈ S, f i) q = ∑ i ∈ S, value g (f i) q := by
  rw [map_sum, Finset.sum_apply]

theorem single_mix (v : I) (h : I → ℝ) (F : Reading I) (q : I → ℝ) :
    act (mix g (Pi.single v 1) h) F q = ∑ b, ENNReal.ofReal (h b) * act (bare g v b) F q := by
  rw [mix_apply, Finset.sum_eq_single_of_mem v (Finset.mem_univ _) fun j _ hj => by
    rw [Pi.single_eq_of_ne hj, ENNReal.ofReal_zero, zero_mul], Pi.single_eq_same,
    ENNReal.ofReal_one, one_mul]

theorem single_pair (v b : I) (F : Reading I) (q : I → ℝ) :
    act (mix g (Pi.single v 1) (Pi.single b 1)) F q = act (bare g v b) F q := by
  rw [single_mix, Finset.sum_eq_single_of_mem b (Finset.mem_univ _) fun j _ hj => by
    rw [Pi.single_eq_of_ne hj, ENNReal.ofReal_zero, zero_mul], Pi.single_eq_same,
    ENNReal.ofReal_one, one_mul]

/-- The arm with `2 l` cuts is part of the table with `l` double labels of each sign. -/
theorem cuts_le (a W : I → ℝ≥0) (f : Poly I) (l : ℕ) (v : I) (hq : 0 ≤ q) :
    cuts g a (weight W) (value g f) (2 * l) (Pi.single v 1) q ≤
      value g (X (Sum.inl v) * (outer W * (f * (plus a ^ l * minus a ^ l)))) q := by
  induction l generalizing v q with
  | zero =>
    have h : X (Sum.inl v) * (outer W * (f * (plus a ^ 0 * minus a ^ 0))) =
        ∑ b, C (W b) * (X (Sum.inl v) * (X (Sum.inr b) * f)) := by
      rw [pow_zero, pow_zero, mul_one, mul_one, outer_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [h, value_sum]
    change act (mix g (Pi.single v 1) (weight W)) _ q ≤ _
    rw [single_mix]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [value_C, ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_right (lower g hq v b f) _
  | succ l ih =>
    set Q : Poly I := outer W * (f * (plus a ^ l * minus a ^ l)) with hQ
    let G (x : I) : Poly I := X (Sum.inl x) * Q
    let K (y : I) : Poly I := X (Sum.inr y) * (plus a * Q)
    have hi (y : I) (s : I → ℝ) (hs : 0 ≤ s) :
        cuts g a (weight W) (value g f) (2 * l + 1) (Pi.single y 1) s ≤ value g (K y) s := by
      have h : K y = ∑ x, C (a x) * (X (Sum.inl x) * (X (Sum.inr y) * G x)) := by
        change X (Sum.inr y) * (plus a * Q) = _
        rw [plus_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [h, value_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [value_C, single_pair]
      exact mul_le_mul_right ((Marks.below _ hs fun t ht _ => ih x ht).trans (lower g hs x y (G x))) _
    have h : X (Sum.inl v) * (outer W * (f * (plus a ^ (l + 1) * minus a ^ (l + 1)))) =
        ∑ y, C (a y) * (X (Sum.inl v) * (X (Sum.inr y) * K y)) := by
      rw [show X (Sum.inl v) * (outer W * (f * (plus a ^ (l + 1) * minus a ^ (l + 1)))) =
        X (Sum.inl v) * (minus a * (plus a * Q)) by rw [hQ]; ring, minus_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [h, value_sum]
    change ∑ y, (a y : ℝ≥0∞) * act (mix g (Pi.single y 1) (Pi.single v 1))
      (cuts g a (weight W) (value g f) (2 * l + 1) (Pi.single y 1)) q ≤ _
    refine Finset.sum_le_sum fun y _ => ?_
    rw [value_C, Site.mix_flip g _ _ (measurable_cuts g a _ (measurable_value g f) _ _), single_pair]
    exact mul_le_mul_right ((Marks.below _ hq fun t ht _ => hi y t ht).trans
      (lower g hq v y (K y))) _

omit [DecidableEq I] in
theorem pderiv_outer (W : I → ℝ≥0) (b : I) : pderiv (Sum.inr b) (outer W) = C (W b) := by
  rw [outer, map_sum, Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_self, mul_one]
  · intro c _ hc
    rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne (by simpa using hc), mul_zero]

/-- The table of `k` equal arms: every pairing gives the same product of chains. -/
theorem value_arms (W : I → ℝ≥0) (v : I) (k : ℕ) (hq : 0 ≤ q) :
    value g (X (Sum.inl v) ^ k * outer W ^ k) q =
      (k.factorial : ℝ≥0∞) * iterate (mix g (Pi.single v 1) (weight W)) k (Z g) q := by
  induction k generalizing q with
  | zero => simp [iterate, value_one]
  | succ k ih =>
    have hd (b : I) : pderiv (Sum.inr b) (X (Sum.inl v) ^ k * outer W ^ (k + 1) : Poly I) =
        C (((k + 1 : ℕ) : ℝ≥0) * W b) * (X (Sum.inl v) ^ k * outer W ^ k) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow, pderiv_outer,
        MvPolynomial.pderiv_X_of_ne (by simp), smul_zero, smul_zero, smul_zero, add_zero,
        Nat.add_sub_cancel, map_mul, map_natCast]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
    have hm : Measurable (iterate (mix g (Pi.single v 1) (weight W)) k (Z g)) :=
      measurable_iterate _ (measurable_Z g) k
    rw [show X (Sum.inl v) ^ (k + 1) * outer W ^ (k + 1) =
      X (Sum.inl v) * (X (Sum.inl v) ^ k * outer W ^ (k + 1)) by ring, pull g hq, iterate,
      single_mix, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hs (s : I → ℝ) (h : 0 ≤ s) :
        value g (pderiv (Sum.inr b) (X (Sum.inl v) ^ k * outer W ^ (k + 1))) s =
          ((((k + 1 : ℕ) : ℝ≥0∞) * W b) * (k.factorial : ℝ≥0∞)) *
            iterate (mix g (Pi.single v 1) (weight W)) k (Z g) s := by
      rw [hd, value_C, ih h, mul_assoc _ (k.factorial : ℝ≥0∞)]
      push_cast
      rfl
    rw [Marks.congr _ hq fun s h _ => hs s h, act_scale _ hm, ENNReal.ofReal_coe_nnreal,
      Nat.factorial_succ]
    push_cast
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut
end
