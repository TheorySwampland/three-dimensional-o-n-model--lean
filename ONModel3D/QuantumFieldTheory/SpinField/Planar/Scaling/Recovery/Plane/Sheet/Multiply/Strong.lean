module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Multiply
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniformly bounded multipliers converging in scalar mean square
converge strongly on complex L². The square of a fixed vector
controls the tail above each cutoff. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

private theorem integral_square (X : Lp ℂ 2 μ) : (∫ ω, ‖X ω‖^2 ∂μ) = ‖X‖^2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) X
  rw [L2.inner_def] at h
  simp only [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,integral_ofReal] at h
  exact Complex.ofReal_injective h

/-- Mean-square convergence of real contractive multipliers gives
strong convergence on every fixed complex square-integrable vector. -/
theorem mul_strong [IsFiniteMeasure μ] (F : ℕ → Ω → ℝ) (H : Ω → ℝ)
    (hF : ∀ n, Measurable (F n)) (hH : Measurable H)
    (hFb : ∀ n ω, |F n ω| ≤ 1) (hHb : ∀ ω, |H ω| ≤ 1)
    (hlim : Tendsto (fun n => ∫ ω, (F n ω-H ω)^2 ∂μ) atTop (𝓝 0))
    (X : Lp ℂ 2 μ) :
    Tendsto (fun n => mul μ (F n) (hF n) (hFb n) X) atTop
      (𝓝 (mul μ H hH hHb X)) := by
  let Y (n : ℕ) := mul μ (F n) (hF n) (hFb n) X - mul μ H hH hHb X
  let w (ω : Ω) := ‖X ω‖^2
  let d (n : ℕ) (ω : Ω) := (F n ω-H ω)^2
  let tail (k : ℕ) (ω : Ω) := max (w ω-k) 0
  have hw : Integrable w μ := (Lp.memLp X).norm.integrable_sq
  have hwm : AEStronglyMeasurable w μ := hw.aestronglyMeasurable
  have htailm (k : ℕ) : AEStronglyMeasurable (tail k) μ :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable
      (hwm.sub (aestronglyMeasurable_const (b := (k:ℝ))))
  have htailb (k : ℕ) (ω : Ω) : ‖tail k ω‖ ≤ w ω := by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (Nat.cast_nonneg k)) (sq_nonneg _)
  have htaili (k : ℕ) : Integrable (tail k) μ :=
    hw.mono' (htailm k) (.of_forall (htailb k))
  have htailLim : Tendsto (fun k => ∫ ω, tail k ω ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ]
    refine tendsto_integral_of_dominated_convergence w htailm hw
      (fun k => .of_forall (htailb k)) (.of_forall fun ω => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (w ω)] with k hk
    exact (max_eq_right (sub_nonpos.mpr hk)).symm
  have htail₄ : Tendsto (fun k => 4*(∫ ω, tail k ω ∂μ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using htailLim.const_mul 4
  have hdiff (n : ℕ) (ω : Ω) : |F n ω-H ω| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (hFb n ω) (hHb ω)).trans_eq (by norm_num))
  have hdi (n : ℕ) : Integrable (d n) μ := by
    have hM : MemLp (fun ω => F n ω-H ω) 2 μ := MemLp.of_bound
      ((hF n).sub hH).aestronglyMeasurable 2 (.of_forall fun ω =>
        (Real.norm_eq_abs _).trans_le (hdiff n ω))
    exact hM.integrable_sq
  have hsq (n : ℕ) : ‖Y n‖^2 = ∫ ω, d n ω*w ω ∂μ := by
    refine (integral_square μ _).symm.trans (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_sub (mul μ (F n) (hF n) (hFb n) X) (mul μ H hH hHb X),
      mul_ae μ (F n) (hF n) (hFb n) X,mul_ae μ H hH hHb X] with ω hY h₁ h₂
    change (‖Y n ω‖ ^ 2) = (F n ω-H ω)^2*‖X ω‖^2
    rw [hY,Pi.sub_apply,h₁,h₂,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,mul_pow,sq_abs]
  have hcost (n k : ℕ) :
      ‖Y n‖^2 ≤ (k:ℝ)*(∫ ω, d n ω ∂μ) + 4*(∫ ω, tail k ω ∂μ) := by
    rw [hsq,← integral_const_mul,← integral_const_mul,← integral_add
      ((hdi n).const_mul _) ((htaili k).const_mul _)]
    refine integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (((hdi n).const_mul _).add ((htaili k).const_mul _)) (.of_forall fun ω => ?_)
    have hu : d n ω ≤ 4 := by
      dsimp only [d]
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hdiff n ω) 2).trans_eq (by norm_num)
    have hv : w ω ≤ (k:ℝ)+tail k ω := by
      have ht : w ω-(k:ℝ) ≤ tail k ω := le_max_left _ _
      linarith only [ht]
    calc
      d n ω*w ω ≤ d n ω*((k:ℝ)+tail k ω) := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
      _ = (k:ℝ)*d n ω + d n ω*tail k ω := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (le_max_right _ _))
  have hsqLim : Tendsto (fun n => ‖Y n‖^2) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (sq_nonneg _),?_⟩
    intro ε hε
    have hhalf : 0 < ε/2 := div_pos hε (by norm_num)
    obtain ⟨k,hk⟩ := (htail₄.eventually_lt_const hhalf).exists
    have hn : Tendsto (fun n => (k:ℝ)*(∫ ω, d n ω ∂μ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hlim.const_mul (k:ℝ)
    filter_upwards [hn.eventually_lt_const hhalf] with n hnear
    exact (hcost n k).trans_lt ((add_lt_add hnear hk).trans_eq (by ring))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  change Tendsto (fun n => ‖Y n‖) atTop (𝓝 0)
  have hs := (Real.continuous_sqrt.tendsto (0:ℝ)).comp hsqLim
  change Tendsto (fun n => √(‖Y n‖^2)) atTop (𝓝 √(0:ℝ)) at hs
  have he : (fun n => √(‖Y n‖^2)) = fun n => ‖Y n‖ :=
    funext fun n => Real.sqrt_sq (norm_nonneg _)
  rwa [he,Real.sqrt_zero] at hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet
end
