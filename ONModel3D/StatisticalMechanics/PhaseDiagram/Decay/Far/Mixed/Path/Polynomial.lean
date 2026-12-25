module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Path.Read

/-! A polynomial test with nonnegative contributions from both possible endpoints
has a nonnegative pairing. All integrals of its coefficients are finite, since
each is part of a nonnegative planar table. -/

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
open scoped Polynomial

omit [DecidableEq I] in
theorem read_linear (a : I → ℝ≥0) (q : I → ℝ) (R : Duration.Cut.Poly I) (S : Finset ℕ)
    (c : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n)) :
    read g a q R (fun x => ∑ n ∈ S, c n * f n x) =
      ∑ n ∈ S, c n * read g a q R (f n) := by
  have hi (n : ℕ) : Integrable
      (fun z => (planar (place q z) R).re * f n (double a q z) * weigh g q z) (XY.product I) :=
    integrable_phase g (F := fun z => (planar (place q z) R).re * f n (double a q z))
      ((continuous_table q R).mul ((hf n).comp (continuous_double _ _))) q
  simp only [read, ← integral_const_mul]
  rw [← integral_finsetSum _ fun n _ => (hi n).const_mul _]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq I] in
theorem read_poly (a : I → ℝ≥0) (R : Duration.Cut.Poly I) (hq : 0 ≤ q) (P : ℝ[X]) :
    read g a q R (fun x => P.eval x) = ∑ n ∈ Finset.range (P.natDegree + 1),
      P.coeff n * (value g (R * twins a ^ n) q).toReal := by
  rw [show (fun x => P.eval x) = (fun x => ∑ n ∈ Finset.range (P.natDegree + 1),
    P.coeff n * x ^ n) from funext fun x => P.eval_eq_sum_range x,
    read_linear g a q R _ _ (fun n x => x ^ n) (fun n => continuous_id.pow n)]
  simp only [read_pow g a R hq]

omit [DecidableEq I] in
theorem turn_poly (a : I → ℝ≥0) (R : Duration.Cut.Poly I) (P : ℝ[X]) {s : I → ℝ} (hs : 0 ≤ s)
    (hsq : s ≤ q) {e : ℕ} (he : e < 2) :
    read g a s R (turn e (total a q - total a s) (fun x => P.eval x)) =
      ∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n * (residue g a q R n e s).toReal := by
  set L := total a q - total a s
  have hf (n : ℕ) : Continuous (turn e L (fun x => x ^ n)) := by
    unfold turn
    by_cases h : e = 0
    · simp only [h, ↓reduceIte]; fun_prop
    · simp only [h, ↓reduceIte]; fun_prop
  have h (x : ℝ) : turn e L (fun x => P.eval x) x = ∑ n ∈ Finset.range (P.natDegree + 1),
      P.coeff n * turn e L (fun x => x ^ n) x := by
    unfold turn
    by_cases h : e = 0
    · simp only [h, ↓reduceIte, Polynomial.eval_eq_sum_range]
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp only [h, ↓reduceIte, Polynomial.eval_eq_sum_range]
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
  rw [funext h, read_linear g _ _ _ _ _ _ hf]
  exact Finset.sum_congr rfl fun n _ => by rw [residue_real g a R hs hsq n he]

theorem strand_positive (a : I → ℝ≥0) (R : Duration.Cut.Poly I) (v w : I) (P : ℝ[X])
    (hq : 0 ≤ q) {e : ℕ} (he : e < 2) (hf : ∀ n, strand g a R v w n e q ≠ ⊤)
    (hp : ∀ s, 0 ≤ s → s ≤ q →
      0 ≤ read g a s R (turn e (total a q - total a s) (fun x => P.eval x))) :
    0 ≤ ∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n * (strand g a R v w n e q).toReal := by
  let μ := Walk.paths g v w (initial q)
  let f (n : ℕ) (t : History I) := residue g a q R n e (t 0)
  have hm (n : ℕ) : Measurable (f n) :=
    (measurable_residue g a q R n e).comp (measurable_pi_apply 0)
  have hf' (n : ℕ) : ∫⁻ t, f n t ∂μ ≠ ⊤ := (strand_mass g a R v w n e hq) ▸ hf n
  have hi (n : ℕ) : Integrable (fun t => (f n t).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top (hm n).aemeasurable (hf' n)
  have heq (n : ℕ) : (strand g a R v w n e q).toReal = ∫ t, (f n t).toReal ∂μ := by
    rw [integral_toReal (hm n).aemeasurable (ae_lt_top (hm n) (hf' n))]
    exact congrArg ENNReal.toReal (strand_mass g a R v w n e hq)
  simp only [heq, ← integral_const_mul]
  rw [← integral_finsetSum _ fun n _ => (hi n).const_mul _]
  refine integral_nonneg_of_ae ?_
  filter_upwards [Remainder.chain_support g v w hq] with t ht
  exact (hp _ ht.1 ht.2).trans_eq (turn_poly g a R P ht.1 ht.2 he)

/-- Stop a positive leg at either sign and read the corresponding part of the test. -/
theorem start_positive (a : I → ℝ≥0) (R : Duration.Cut.Poly I) (v : I) (P : ℝ[X])
    (hq : 0 ≤ q)
    (h₀ : ∀ w s, 0 ≤ s → s ≤ q → 0 ≤ read g a s (pderiv (Sum.inr w) R)
      (turn 0 (total a q - total a s) (fun x => P.eval x)))
    (h₁ : ∀ w s, 0 ≤ s → s ≤ q → 0 ≤ read g a s (pderiv (Sum.inl w) R)
      (turn 1 (total a q - total a s) (fun x => P.eval x))) :
    0 ≤ read g a q (X (Sum.inl v) * R) (fun x => P.eval x) := by
  let A (n : ℕ) (w : I) := strand g a (pderiv (Sum.inr w) R) v w n 0 q
  let B (n : ℕ) (w : I) := strand g a (pderiv (Sum.inl w) R) v w n 1 q
  have hv (n : ℕ) : value g (X (Sum.inl v) * R * twins a ^ n) q = ∑ w, (A n w + B n w) := by
    rw [mul_assoc]
    exact split_strand g a R n (by norm_num : 0 < 2) v hq
  have hf (n : ℕ) (w : I) : A n w + B n w ≠ ⊤ := by
    have h := value_ne_top g (X (Sum.inl v) * R * twins a ^ n) q
    rw [hv] at h
    exact ENNReal.sum_ne_top.mp h w (Finset.mem_univ _)
  have ha (n : ℕ) (w : I) := (ENNReal.add_ne_top.mp (hf n w)).1
  have hb (n : ℕ) (w : I) := (ENNReal.add_ne_top.mp (hf n w)).2
  rw [read_poly g a _ hq]
  simp only [hv, ENNReal.toReal_sum (fun w _ => hf _ w), ENNReal.toReal_add (ha _ _) (hb _ _),
    Finset.mul_sum, mul_add]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun w _ => ?_
  rw [Finset.sum_add_distrib]
  exact add_nonneg (strand_positive g a _ v w P hq (by norm_num : 0 < 2) (fun n => ha n w) (h₀ w))
    (strand_positive g a _ v w P hq (by norm_num : 1 < 2) (fun n => hb n w) (h₁ w))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Path
end
