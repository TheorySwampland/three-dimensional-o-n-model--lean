module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Basic

/-! The moments in the last counting argument of `switch/visit/mixed.md`.
Inserting a positive and a negative label and summing both gives
multiplication by the squared modulus of a finite window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Mixed

open MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped ComplexConjugate

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}

def insertPair (D : Finset Site) (q : Site → XY.Charge Site) (T : XY.Charge Site → ℝ)
    (p : XY.Charge Site) : ℝ :=
  ∑ i ∈ D, ∑ j ∈ D, T (p * (q i / q j))

def power (ν : ProbabilityMeasure (SpinConfiguration 2)) (D E : Finset Site) (n : ℕ) : ℝ :=
  insertPair E (fun x => XY.evaluation x ^ 2) ((insertPair D XY.evaluation)^[n] (corr ν)) 1

theorem power_zero (hν : IsFreeBoundaryState β ν) (D E : Finset Site) :
    power ν D E 0 = ∑ x ∈ E, ∑ y ∈ E, Charge.kernel ν (x-y) := by
  simp only [power, insertPair, Function.iterate_zero_apply, one_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← Charge.integral_kernel hν]
  apply integral_congr_ae
  filter_upwards with σ
  rw [div_pow]
  rfl

theorem power_one (ν : ProbabilityMeasure (SpinConfiguration 2)) (D E : Finset Site) :
    power ν D E 1 = ∑ x ∈ E, ∑ y ∈ E, ∑ i ∈ D, ∑ j ∈ D, mixed ν x y i j := by
  simp only [power, Function.iterate_one, insertPair, one_mul]
  rfl

def signal (D : Finset Site) (q : Site → XY.Charge Site) (σ : SpinConfiguration 2) : ℝ :=
  ‖∑ i ∈ D, (q i (fun x => XY.point (σ x)) : ℂ)‖

private theorem continuous_charge (p : XY.Charge Site) :
    Continuous fun σ : SpinConfiguration 2 => p (fun x => XY.point (σ x)) :=
  (map_continuous p).comp (continuous_pi fun x => XY.point.continuous.comp (continuous_apply x))

theorem continuous_signal (D : Finset Site) (q : Site → XY.Charge Site) :
    Continuous (signal D q) :=
  (continuous_finsetSum D fun i _ => continuous_subtypeVal.comp (continuous_charge (q i))).norm

private def weighted (ν : ProbabilityMeasure (SpinConfiguration 2)) (H : SpinConfiguration 2 → ℝ)
    (p : XY.Charge Site) : ℝ :=
  ∫ σ, H σ * XY.re (p (fun x => XY.point (σ x))) ∂ν.toMeasure

private theorem sum_real (D : Finset Site) (w : Circle) (z : Site → Circle) :
    (∑ i ∈ D, ∑ j ∈ D, XY.re (w * (z i / z j))) =
      ‖∑ i ∈ D, (z i : ℂ)‖ ^ 2 * XY.re w := by
  let t := ∑ i ∈ D, (z i : ℂ)
  have h : ‖t‖ ^ 2 * XY.re w = ((w : ℂ) * (t * conj t)).re := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
    rfl
  rw [h]
  simp only [t, map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, Complex.re_sum, div_eq_mul_inv, XY.re, Circle.coe_mul,
    Circle.coe_inv_eq_conj]

private theorem insert_weighted (ν : ProbabilityMeasure (SpinConfiguration 2))
    (D : Finset Site) (q : Site → XY.Charge Site) {H : SpinConfiguration 2 → ℝ}
    (hH : Continuous H) :
    insertPair D q (weighted ν H) = weighted ν (fun σ => H σ * signal D q σ ^ 2) := by
  funext p
  have hi (u : XY.Charge Site) :
      Integrable (fun σ => H σ * XY.re (u (fun x => XY.point (σ x)))) ν.toMeasure :=
    (hH.mul (XY.continuous_re.comp (continuous_charge u))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  unfold insertPair weighted
  simp_rw [← integral_finsetSum D (fun j _ => hi (p * (q _ / q j)))]
  rw [← integral_finsetSum D (fun i _ => integrable_finsetSum D fun j _ => hi (p * (q i / q j)))]
  apply integral_congr_ae
  filter_upwards with σ
  simp only [← Finset.mul_sum, mul_assoc]
  exact congrArg (H σ * ·) (sum_real D (p (fun x => XY.point (σ x)))
    (fun i => q i (fun x => XY.point (σ x))))

private theorem iterate_weighted (ν : ProbabilityMeasure (SpinConfiguration 2))
    (D : Finset Site) (n : ℕ) :
    (insertPair D XY.evaluation)^[n] (corr ν) =
      weighted ν (fun σ => (signal D XY.evaluation σ ^ 2) ^ n) := by
  induction n with
  | zero =>
    funext p
    simp [weighted, corr]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, insert_weighted]
    · simp only [pow_succ]
    · exact ((continuous_signal D XY.evaluation).pow 2).pow n

theorem power_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (D E : Finset Site) (n : ℕ) :
    power ν D E n =
      ∫ σ, (signal D XY.evaluation σ ^ 2) ^ n *
        signal E (fun x => XY.evaluation x ^ 2) σ ^ 2 ∂ν.toMeasure := by
  rw [power, iterate_weighted, insert_weighted]
  · simp [weighted, XY.re]
  · exact ((continuous_signal D XY.evaluation).pow 2).pow n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Mixed
end
