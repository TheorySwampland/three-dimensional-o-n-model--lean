module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near.Remainder.Real
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue

/-! Two positive labels against a nondecreasing function of the double labels have a
nonnegative mean in a planar model, arrival/remote.md (4). It holds for polynomials by
the time of one chain and passes to all functions with a continuous derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Remainder

open MeasureTheory Set
open scoped ENNReal NNReal ComplexConjugate Polynomial
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Duration.Cut

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)
  {q : I → ℝ} {a : I → ℝ≥0}

/-- The two positive labels. -/
def legs (q : I → ℝ) (v w : I) (z : I → Circle) : ℝ := (place q z v * place q z w).re

/-- The pairing of two positive labels with a function of the double labels. -/
def pairing (a : I → ℝ≥0) (q : I → ℝ) (v w : I) (h : ℝ → ℝ) : ℝ :=
  ∫ z, legs q v w z * h (double a q z) * weigh g q z ∂XY.product I

omit [DecidableEq I] [Fintype I] in
theorem continuous_legs (q : I → ℝ) (v w : I) : Continuous (legs q v w) := by
  have hc (x : I) : Continuous fun z : I → Circle => place q z x :=
    continuous_const.mul (continuous_subtypeVal.comp (continuous_apply x))
  exact Complex.continuous_re.comp ((hc v).mul (hc w))

theorem chain_support (v w : I) (hq : 0 ≤ q) :
    ∀ᵐ t ∂Walk.paths g v w (initial q), 0 ≤ t 0 ∧ t 0 ≤ q := by
  have hm : MeasurableSet {s : I → ℝ | 0 ≤ s ∧ s ≤ q} :=
    (isClosed_Ici.inter isClosed_Iic).measurableSet
  have h := bare_eval g (F := {s : I → ℝ | 0 ≤ s ∧ s ≤ q}ᶜ.indicator 1)
    (measurable_one.indicator hm.compl) q v w
  rw [Marks.congr (H := fun _ => 0) _ hq fun s h1 h2 => indicator_of_notMem
    (fun hn : s ∈ {s : I → ℝ | 0 ≤ s ∧ s ≤ q}ᶜ => hn ⟨h1, h2⟩) _, Marks.act_zero] at h
  have hc : Measurable fun t : History I =>
      {s : I → ℝ | 0 ≤ s ∧ s ≤ q}ᶜ.indicator (1 : (I → ℝ) → ℝ≥0∞) (t 0) :=
    (measurable_one.indicator hm.compl).comp (measurable_pi_apply 0)
  filter_upwards [(lintegral_eq_zero_iff hc).mp h.symm] with t ht
  by_contra hn
  have : ({s : I → ℝ | 0 ≤ s ∧ s ≤ q}ᶜ.indicator (1 : (I → ℝ) → ℝ≥0∞)) (t 0) = 1 :=
    indicator_of_mem hn _
  exact one_ne_zero (this.symm.trans ht)

/-- One power of the double labels. -/
theorem pairing_power (v w : I) (hq : 0 ≤ q) (n : ℕ) :
    Integrable (fun t : History I => (odd g a q n (t 0)).toReal)
        (Walk.paths g v w (initial q)) ∧
      pairing g a q v w (fun x => x ^ n) =
        ∫ t, (odd g a q n (t 0)).toReal ∂Walk.paths g v w (initial q) := by
  have hm : Measurable fun t : History I => odd g a q n (t 0) :=
    (measurable_odd g a q n).comp (measurable_pi_apply 0)
  have h1 : ∫⁻ t, odd g a q n (t 0) ∂Walk.paths g v w (initial q) =
      value g (MvPolynomial.X (Sum.inl v) * (MvPolynomial.X (Sum.inl w) * twins a ^ n)) q := by
    rw [← bare_eval g (measurable_odd g a q n) q v w, table_odd g a v w n hq]
    rfl
  have h2 : ∫⁻ t, odd g a q n (t 0) ∂Walk.paths g v w (initial q) ≠ ⊤ := by
    rw [h1]
    exact value_ne_top g _ q
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable h2, ?_⟩
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm h2), h1, ← integral_planar, pairing]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [map_mul, map_mul, map_pow,
    show planar (fun x => (Real.sqrt (q x) : ℂ) * (z x : ℂ)) (twins a) = _ from planar_twins hq z,
    ← mul_assoc, ← Complex.ofReal_pow, Complex.re_mul_ofReal]
  congr 2
  simp [legs, planar]

theorem pairing_polynomial (v w : I) (hq : 0 ≤ q) (P : ℝ[X]) :
    pairing g a q v w (fun x => P.eval x) =
      ∫ t, spreadAt g a q (t 0) (fun x => P.eval x) ∂Walk.paths g v w (initial q) := by
  have h1 : pairing g a q v w (fun x => P.eval x) =
      ∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n * pairing g a q v w fun x => x ^ n := by
    have hi (n : ℕ) : Integrable (fun z => legs q v w z * double a q z ^ n * weigh g q z)
        (XY.product I) := integrable_phase g (F := fun z => legs q v w z * double a q z ^ n)
      ((continuous_legs q v w).mul ((continuous_double a q).pow n)) q
    have he (z : I → Circle) : legs q v w z * P.eval (double a q z) * weigh g q z =
        ∑ n ∈ Finset.range (P.natDegree + 1),
          P.coeff n * (legs q v w z * double a q z ^ n * weigh g q z) := by
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ => by ring
    simp only [pairing, he]
    rw [integral_finsetSum _ fun n _ => (hi n).const_mul _]
    simp only [integral_const_mul]
  have h2 (s : I → ℝ) : spreadAt g a q s (fun x => P.eval x) =
      ∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n * spreadAt g a q s fun x => x ^ n := by
    let F (n : ℕ) (z : I → Circle) : ℝ := ((double a s z + (total a q - total a s)) ^ n -
      (double a s z - (total a q - total a s)) ^ n) / 2
    have hF (n : ℕ) : Continuous (F n) :=
      ((((continuous_double a s).add continuous_const).pow n).sub
        (((continuous_double a s).sub continuous_const).pow n)).div_const 2
    have he (z : I → Circle) : (P.eval (double a s z + (total a q - total a s)) -
        P.eval (double a s z - (total a q - total a s))) / 2 * weigh g s z =
        ∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n * (F n z * weigh g s z) := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib,
        Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ => by simp only [F]; ring
    simp only [spreadAt, he]
    rw [integral_finsetSum _ fun n _ => (integrable_phase g (hF n) s).const_mul _]
    simp only [integral_const_mul]
    rfl
  rw [h1]
  simp only [(pairing_power g v w hq _).2]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun n _ => (pairing_power g v w hq n).1.const_mul _]
  refine integral_congr_ae ?_
  filter_upwards [chain_support g v w hq] with t ht
  rw [h2]
  exact Finset.sum_congr rfl fun n _ => by rw [(odd_real g ht.1 ht.2 n).2]

/-- Nondecreasing polynomials. -/
theorem pairing_polynomial_nonneg (v w : I) (hq : 0 ≤ q) (P : ℝ[X])
    (hP : MonotoneOn (fun x => P.eval x) (Icc (-total a q) (total a q))) :
    0 ≤ pairing g a q v w fun x => P.eval x := by
  rw [pairing_polynomial g v w hq]
  refine integral_nonneg_of_ae ?_
  filter_upwards [chain_support g v w hq] with t ht
  refine integral_nonneg fun z => mul_nonneg (div_nonneg (sub_nonneg.mpr ?_) zero_le_two)
    (weigh_nonneg g _ z)
  have h1 := abs_le.mp (abs_double_le (a := a) ht.1 z)
  have h2 : total a (t 0) ≤ total a q := by
    have := elapsed_real (a := a) ht.2
    have h3 : 0 ≤ (Duration.Cut.elapsed a q (t 0)).toReal := ENNReal.toReal_nonneg
    linarith
  exact hP ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Remainder
end
