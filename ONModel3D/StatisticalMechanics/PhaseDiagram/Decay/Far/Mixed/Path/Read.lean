module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Path.Parity

/-! At a cut the real double label is shifted by the elapsed time of the strand.
The two assignments of its colour give a half-sum or a half-difference. -/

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

/-- The even and odd parts of a translated function. -/
def turn (e : ℕ) (L : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  if e = 0 then (h (x + L) + h (x - L)) / 2 else (h (x + L) - h (x - L)) / 2

theorem turn_pow {e : ℕ} (he : e < 2) (y L : ℝ) (n : ℕ) :
    turn e L (fun x => x ^ n) y =
      ∑ k ∈ Finset.range (n + 1), (if k % 2 = e then (n.choose k : ℝ) else 0) *
        (L ^ k * y ^ (n - k)) := by
  rcases show e = 0 ∨ e = 1 by omega with rfl | rfl
  · rw [turn, ite_eq_left rfl, add_comm y L, sub_eq_neg_add y L, add_pow, add_pow,
      ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [ite_eq_left h, Even.neg_pow (Nat.even_iff.mpr h)]
      ring
    · rw [ite_eq_right (by omega), Odd.neg_pow (Nat.odd_iff.mpr h)]
      ring
  · exact (Remainder.odd_binomial y L n).symm

omit [DecidableEq I] in
/-- The spin table of the remaining graph. -/
def read (a : I → ℝ≥0) (q : I → ℝ) (R : Duration.Cut.Poly I) (h : ℝ → ℝ) : ℝ :=
  ∫ z, (planar (place q z) R).re * h (double a q z) * weigh g q z ∂XY.product I

omit [Fintype I] [DecidableEq I] in
theorem continuous_table (q : I → ℝ) (R : Duration.Cut.Poly I) :
    Continuous fun z => (planar (place q z) R).re :=
  Complex.continuous_re.comp ((continuous_planar R).comp (continuous_pi fun x =>
    continuous_const.mul (continuous_subtypeVal.comp (continuous_apply x))))

omit [DecidableEq I] in
theorem read_pow (a : I → ℝ≥0) (R : Duration.Cut.Poly I) (hq : 0 ≤ q) (n : ℕ) :
    read g a q R (fun x => x ^ n) = (value g (R * twins a ^ n) q).toReal := by
  rw [← integral_planar]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [map_mul, map_pow, show planar (fun x => (Real.sqrt (q x) : ℂ) * (z x : ℂ)) (twins a) = _
    from Remainder.planar_twins hq z, ← Complex.ofReal_pow, Complex.re_mul_ofReal]

/-- The remaining table with a shift of the given parity. -/
def residue (a : I → ℝ≥0) (q : I → ℝ) (R : Duration.Cut.Poly I) (n e : ℕ) : Reading I := fun s =>
  ∑ k ∈ Finset.range (n + 1),
    (if k % 2 = e then ((2 ^ k * n.choose k : ℕ) : ℝ≥0∞) else 0) *
      (elapsed a q s ^ k * value g (R * twins a ^ (n - k)) s)

omit [DecidableEq I] in
theorem measurable_residue (a : I → ℝ≥0) (q : I → ℝ) (R : Duration.Cut.Poly I) (n e : ℕ) :
    Measurable (residue g a q R n e) :=
  Finset.measurable_fun_sum _ fun _ _ =>
    (((measurable_elapsed a q).pow_const _).mul (measurable_value g _)).const_mul _

theorem strand_mass (a : I → ℝ≥0) (R : Duration.Cut.Poly I) (v w : I) (n e : ℕ) (hq : 0 ≤ q) :
    strand g a R v w n e q =
      ∫⁻ t, residue g a q R n e (t 0) ∂Walk.paths g v w (initial q) := by
  have hm (k : ℕ) : Measurable fun s => elapsed a q s ^ k * value g (R * twins a ^ (n - k)) s :=
    ((measurable_elapsed a q).pow_const k).mul (measurable_value g _)
  rw [← bare_eval g (measurable_residue g a q R n e) q v w, strand]
  unfold residue
  rw [Marks.act_sum _ _ fun k _ => (hm k).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [act_scale _ (hm k)]
  have h := cuts_power g a (Pi.single w 1) (measurable_value g (R * twins a ^ (n - k))) k 0
    (Pi.single v 1) hq
  rw [Nat.factorial_zero, Nat.cast_one, one_mul, zero_add, cuts, single_pair] at h
  rw [h, ways]
  split_ifs
  · rw [← mul_assoc, ← Nat.cast_mul, Nat.descFactorial_eq_factorial_mul_choose]
    congr 2
    ring
  · rw [zero_mul, zero_mul]

omit [DecidableEq I] in
theorem residue_real (a : I → ℝ≥0) (R : Duration.Cut.Poly I) {s : I → ℝ} (hs : 0 ≤ s) (hsq : s ≤ q)
    (n : ℕ) {e : ℕ} (he : e < 2) :
    (residue g a q R n e s).toReal =
      read g a s R (turn e (total a q - total a s) (fun x => x ^ n)) := by
  have hc (k : ℕ) : (if k % 2 = e then ((2 ^ k * n.choose k : ℕ) : ℝ≥0∞) else 0) ≠ ⊤ := by
    split_ifs
    exacts [ENNReal.natCast_ne_top _, ENNReal.zero_ne_top]
  have ht (k : ℕ) : (if k % 2 = e then ((2 ^ k * n.choose k : ℕ) : ℝ≥0∞) else 0) *
      (elapsed a q s ^ k * value g (R * twins a ^ (n - k)) s) ≠ ⊤ :=
    ENNReal.mul_ne_top (hc k) (ENNReal.mul_ne_top
      (ENNReal.pow_ne_top (elapsed_ne_top a q s)) (value_ne_top g _ s))
  rw [residue, ENNReal.toReal_sum fun k _ => ht k, read]
  simp only [turn_pow he, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ => by
    refine integrable_phase g ?_ s
    exact (continuous_table s R).mul
      (continuous_const.mul (continuous_const.mul ((continuous_double a s).pow _)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ← read_pow g a R hs, read]
  let c : ℝ := (if k % 2 = e then (n.choose k : ℝ) else 0) * (total a q - total a s) ^ k
  have h1 (z : I → Circle) : (planar (place s z) R).re *
      ((if k % 2 = e then (n.choose k : ℝ) else 0) *
        ((total a q - total a s) ^ k * double a s z ^ (n - k))) * weigh g s z =
      c * ((planar (place s z) R).re * double a s z ^ (n - k) * weigh g s z) := by
    simp only [c]; ring
  simp only [h1]
  rw [integral_const_mul, ← mul_assoc]
  unfold c
  rw [← Remainder.elapsed_real hsq]
  congr 1
  split_ifs
  · rw [ENNReal.toReal_natCast]
    push_cast
    ring
  · simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Path
end
