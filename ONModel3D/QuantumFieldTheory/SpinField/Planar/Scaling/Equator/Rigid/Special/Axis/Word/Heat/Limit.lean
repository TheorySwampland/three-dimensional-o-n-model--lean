module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Heat.Wick
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A bounded continuous insertion can be tested on an almost surely
convergent subsequence. Only the pair moments of the approximating
positive tests enter the bound after taking the limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical NonGaussian.Pairing Finset MeasureTheory Filter
open scoped Topology

variable {Q : FieldLaw 2} {M : MomentFamily 2} {k : ℕ}
    {F : ℕ → Fin k → RealTest} {a : Fin 2} {X : Fin k → Field 2 → ℝ}
    {B : ℝ → ℝ} {L R K : ℝ} {C : Fin k → Fin k → ℝ}

theorem bounded_limit (hm : RepresentsMoments Q M) (hw : WordBound Q)
    (hf : ∀ n i x, 0 ≤ F n i x)
    (he : ∀ᵐ w ∂Q.toMeasure, ∀ i, Tendsto (fun n => w (componentTest a (F n i)))
      atTop (𝓝 (X i w)))
    (hc : ∀ i j, Tendsto (fun n => axisKernel Q (F n) i j) atTop (𝓝 (C i j)))
    (hn : ∀ i j, 0 ≤ C i j) (hr : 0 ≤ R) (hrow : ∀ i, ∑ j, C i j ≤ R)
    (hB : Continuous B) (hk : ∀ x, |B x| ≤ K)
    (hL : 0 ≤ L) (hb : ∀ x, |B x| ≤ L*x^2) :
    (∫ w, ∏ i, |B (X i w)| ∂Q.toMeasure) ≤ (L * (2*R))^k := by
  let Y (n : ℕ) (w : Field 2) := ∏ i, |B (w (componentTest a (F n i)))|
  have hy (n : ℕ) : Continuous (Y n) := continuous_finsetProd _ fun _ _ =>
    (hB.comp (continuous_eval_const _)).abs
  have hl : Tendsto (fun n => ∫ w, Y n w ∂Q.toMeasure) atTop
      (𝓝 (∫ w, ∏ i, |B (X i w)| ∂Q.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => K^k)
      (fun n => (hy n).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      refine .of_forall fun w => ?_
      rw [Real.norm_of_nonneg (show 0 ≤ Y n w from prod_nonneg fun _ _ => abs_nonneg _)]
      exact (prod_le_prod₀ (s := univ)
        (fun i _ => abs_nonneg (B (w (componentTest a (F n i)))))
        (fun i _ => hk (w (componentTest a (F n i))))).trans_eq (Fin.prod_const k K)
    filter_upwards [he] with w hw'
    exact tendsto_finsetProd _ fun i _ => (hB.continuousAt.tendsto.comp (hw' i)).abs
  have hp := tendsto_pairSum (C := fun n i j => axisKernel Q (F n) (copies k i) (copies k j))
    (D := fun i j => C (copies k i) (copies k j))
    (fun i j => hc _ _) univ
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (squared_wick hn hr hrow) (pow_nonneg hL _))
  exact le_of_tendsto_of_tendsto hl (hp.const_mul (L^k))
    (.of_forall fun n => bounded_word hm hw a (hf n) hL hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
