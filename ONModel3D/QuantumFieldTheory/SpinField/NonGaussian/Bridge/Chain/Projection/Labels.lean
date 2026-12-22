module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection.Spin

/-! Sum positive and negative site labels independently. Each insertion multiplies the same planar magnetic window by a complex amplitude or its conjugate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection

open MeasureTheory Sector Prediction
open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LeeYang (mean prior Admits projection)
open scoped InnerProductSpace ComplexConjugate
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r w : I → ℝ} {a : I}

theorem linear_label (H : (I → Spin 2) → ℝ) (hc : Continuous H) (w : I → ℝ) (k : ℕ)
    {F : (I → ℕ) → (I → Spin 2) → ℝ} (hF : ∀ p, Continuous (F p)) :
    labelSum w k (fun p => mean H (F p)) =
      mean H (fun σ => labelSum w k (fun p => F p σ)) := by
  have ht := labelSum_integral w k (μ := prior I 2)
    (f := fun p σ => F p σ * Real.exp (H σ)) (fun p =>
      ((hF p).mul hc.rexp).integrable_of_hasCompactSupport (.of_compactSpace _))
  simp only [mean,div_eq_inv_mul]
  rw [labelSum_mul,ht.2]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  simp only [mul_comm _ (Real.exp _),labelSum_mul]

omit [DecidableEq I] in
theorem linear_sum {J : Type} (H : (I → Spin 2) → ℝ) (hc : Continuous H) (S : Finset J)
    (w : J → ℝ) {F : J → (I → Spin 2) → ℝ} (hF : ∀ p, Continuous (F p)) :
    mean H (fun σ => ∑ p ∈ S, w p * F p σ) = ∑ p ∈ S, w p * mean H (F p) := by
  simp only [mean,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum S (f := fun p σ => w p * (F p σ * Real.exp (H σ))) (fun p _ =>
    ((continuous_const (y := w p)).mul ((hF p).mul hc.rexp)).integrable_of_hasCompactSupport
      (.of_compactSpace _)),Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by rw [integral_const_mul,mul_div_assoc]

omit [Fintype I] [DecidableEq I] in
theorem sum_re {J : Type} [Fintype J] (w : J → ℝ) (f : J → ℂ) (z : ℂ) :
    (∑ i, w i * (f i * z).re) = ((∑ i, (w i:ℂ) * f i) * z).re := by
  simp only [Finset.sum_mul,Complex.re_sum,mul_assoc,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

theorem front (q w : I → ℝ) (z : I → Circle) (k : ℕ) (p n : I → ℕ) (c : ℂ) :
    labelSum w k (fun r => (c * Clone.term q (r+p) n z).re) =
      (planar w q z ^ k * (c * Clone.term q p n z)).re := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [labelSum_succ,pow_succ',mul_assoc]
    unfold planar
    rw [← sum_re]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [add_assoc _ (Pi.single i 1) p,ih,add_comm (Pi.single i 1) p]
    rw [show Pi.single i 1 = Clone.single i from rfl,Clone.term_left]
    exact congrArg (w i * ·) (congrArg Complex.re (by unfold planar; ring))

theorem back (q w : I → ℝ) (z : I → Circle) (k : ℕ) (p n : I → ℕ) :
    labelSum w k (fun r => (Clone.term q p (r+n) z).re) =
      (conj (planar w q z) ^ k * Clone.term q p n z).re := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have he : conj (planar w q z) = ∑ i, (w i:ℂ) * conj (Clone.amplitude q z i) := by
      simp only [planar,map_sum,map_mul,Complex.conj_ofReal]
    rw [labelSum_succ,pow_succ',mul_assoc,he,← sum_re]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [add_assoc _ (Pi.single i 1) n,ih,add_comm (Pi.single i 1) n]
    rw [show Pi.single i 1 = Clone.single i from rfl,Clone.term_right,← he]
    exact congrArg (w i * ·) (congrArg Complex.re (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection
end
