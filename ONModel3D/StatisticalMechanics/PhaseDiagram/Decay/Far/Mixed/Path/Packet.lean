module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Path.Test

/-! The two far legs and two inner legs of equal sign, with any number of balanced
copies of the inner window. The even cuts put back a balanced pair. Each odd cut
consumes two of the four excess signs. The last graph reads the modulus of a
power of the inner window, so its contribution has the required sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Path

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Duration.Cut
open MvPolynomial (X C pderiv)
open Remainder (twins ways total double weigh place integrable_phase continuous_double)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)
  {q : I → ℝ}

variable {a : I → ℝ≥0} {d : ℕ} {R : Duration.Cut.Poly I}

/-- The positive magnetic window. -/
def feed (b : I → ℝ≥0) : Duration.Cut.Poly I := ∑ y, C (b y) * X (Sum.inl y)

/-- Copies of a single window of each sign. -/
def packet (b : I → ℝ≥0) (p n : ℕ) := feed b ^ p * outer b ^ n

omit [DecidableEq I] in
theorem Valid.window {g : Bridge.Graph I E} (b : I → ℝ≥0)
    (hv : ∀ v : I, Valid g a d (X (Sum.inl v) * R)) : Valid g a d (feed b * R) := by
  rw [feed, Finset.sum_mul]
  suffices ∀ S : Finset I, Valid g a d (∑ v ∈ S, C (b v) * X (Sum.inl v) * R) from this _
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert v S h ih =>
    rw [Finset.sum_insert h, mul_assoc]
    exact ((hv v).scale _).add ih

omit [DecidableEq I] in
theorem derivative_feed (b : I → ℝ≥0) (w : I) :
    pderiv (Sum.inl w) (feed b) = C (b w) := by
  rw [feed, map_sum, Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
  · rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_self, mul_one]
  · intro v _ hv
    rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne (by simpa using hv), mul_zero]

omit [DecidableEq I] in
theorem opposite_feed (b : I → ℝ≥0) (w : I) : pderiv (Sum.inr w) (feed b) = 0 := by
  rw [feed, map_sum]
  exact Finset.sum_eq_zero fun v _ => by
    rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne (by simp), mul_zero]

omit [DecidableEq I] in
theorem opposite_outer (b : I → ℝ≥0) (w : I) : pderiv (Sum.inl w) (outer b) = 0 := by
  rw [Duration.Cut.outer, map_sum]
  exact Finset.sum_eq_zero fun v _ => by
    rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne (by simp), mul_zero]

omit [DecidableEq I] in
theorem take_positive (b : I → ℝ≥0) (p n : ℕ) (w : I) :
    pderiv (Sum.inl w) (packet b (p + 1) n) =
      C (((p + 1 : ℕ) : ℝ≥0) * b w) * packet b p n := by
  rw [packet, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow,
    opposite_outer, derivative_feed, Nat.add_sub_cancel, packet]
  simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
  ring

omit [DecidableEq I] in
theorem take_negative (b : I → ℝ≥0) (p n : ℕ) (w : I) :
    pderiv (Sum.inr w) (packet b p n) = C ((n : ℝ≥0) * b w) * packet b p (n - 1) := by
  rw [packet, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow,
    opposite_feed, pderiv_outer, packet]
  simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
  ring

omit [DecidableEq I] in
theorem packet_add (b : I → ℝ≥0) (p n : ℕ) :
    packet b (p + 1) n = feed b * packet b p n := by
  rw [packet, pow_succ', mul_assoc, packet]

omit [DecidableEq I] in
theorem planar_feed (b : I → ℝ≥0) (z : I → ℂ) :
    planar z (feed b) = ∑ x, ((b x : ℝ) : ℂ) * z x := by
  rw [feed, map_sum]
  exact Finset.sum_congr rfl fun x _ => by simp [planar]; exact Or.inl rfl

omit [DecidableEq I] in
theorem planar_packet (b : I → ℝ≥0) (z : I → ℂ) (p n : ℕ) :
    planar z (packet b p n) = (planar z (feed b)) ^ p * (conj (planar z (feed b))) ^ n := by
  have he : planar z (outer b) = conj (planar z (feed b)) := by
    rw [planar_feed, Duration.Cut.outer, map_sum, map_sum]
    exact Finset.sum_congr rfl fun x _ => by simp [planar]; exact Or.inl rfl
  rw [packet, map_mul, map_pow, map_pow, he]

omit [DecidableEq I] in
theorem balanced (a b : I → ℝ≥0) (n : ℕ) : Valid g a 0 (packet b n n) := by
  intro q hq P hp
  refine integral_nonneg fun z => mul_nonneg (mul_nonneg ?_
    (hp _ (abs_le.mp (Remainder.abs_double_le hq z)))) (Remainder.weigh_nonneg _ _ _)
  rw [planar_packet, ← map_pow (starRingEnd ℂ), Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

/-- An excess of two signs. -/
theorem one_pair (a b : I → ℝ≥0) (n : ℕ) (v : I) :
    Valid g a 1 (X (Sum.inl v) * packet b (n + 1) n) := by
  induction n generalizing v with
  | zero =>
    refine Valid.open_path (d := 0) v (by omega) (fun w => ?_) (fun w => ?_)
    · rw [take_negative, Nat.cast_zero, zero_mul, map_zero, zero_mul]
      exact .zero
    · rw [take_positive]
      exact (balanced g a b _).scale _
  | succ n ih =>
    refine Valid.open_path (d := 0) v (by omega) (fun w => ?_) (fun w => ?_)
    · rw [take_negative, Nat.add_sub_cancel, packet_add b (n + 1)]
      exact (Valid.window b ih).scale _
    · rw [take_positive]
      exact (balanced g a b _).scale _

/-- An excess of four signs. -/
theorem two_pair (a b : I → ℝ≥0) (n : ℕ) (v w : I) :
    Valid g a 2 (X (Sum.inl v) * (X (Sum.inl w) * packet b (n + 2) n)) := by
  induction n generalizing v with
  | zero =>
    refine Valid.open_path (d := 1) v (by omega) (fun x => ?_) (fun x => ?_)
    · rw [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne (by simp), take_negative]
      simp only [Nat.cast_zero, zero_mul, map_zero, smul_zero, add_zero]
      exact .zero
    · rw [Derivation.leibniz, take_positive, smul_eq_mul, smul_eq_mul,
        mul_left_comm (X _), MvPolynomial.pderiv_X]
      refine ((one_pair g a b 0 w).scale _).add ?_
      rw [Pi.single_apply]
      split_ifs
      · rw [mul_one, packet_add b 1]; exact Valid.window b (one_pair g a b 0)
      · rw [mul_zero]; exact .zero
  | succ n ih =>
    refine Valid.open_path (d := 1) v (by omega) (fun x => ?_) (fun x => ?_)
    · rw [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne (by simp), take_negative,
        Nat.add_sub_cancel, smul_zero, add_zero, smul_eq_mul, mul_left_comm (X _),
        packet_add b (n + 2), mul_left_comm (X _)]
      exact (Valid.window b ih).scale _
    · rw [Derivation.leibniz, take_positive, smul_eq_mul, smul_eq_mul,
        mul_left_comm (X _), MvPolynomial.pderiv_X]
      refine ((one_pair g a b (n + 1) w).scale _).add ?_
      rw [Pi.single_apply]
      split_ifs
      · rw [mul_one, packet_add b (n + 2)]; exact Valid.window b (one_pair g a b (n + 1))
      · rw [mul_zero]; exact .zero

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Path
end
