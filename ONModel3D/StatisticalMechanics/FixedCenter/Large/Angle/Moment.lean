module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Circle
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Decoupling
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Exponential
import Mathlib.Tactic

/-! Exponential, second and fourth moments of the current for every finite
graph, uniform-phase-diagram/center/angle.md, lines 96–101. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle

open MeasureTheory PhaseDiagram LeeYang
open LayerBridge.Capacity (exchange)
open LayerBridge.Twist (graphWeight continuous_graphWeight graphWeight_pos)

variable {N : ℕ+} {i j : Fin N} {I E L : Type} [Fintype I] [Fintype E] [Fintype L]
  {u v : E → I} {J : E → ℝ}

/-- The conditional average does not change the full mean. -/
theorem mean_cond (h : i ≠ j) (ι : L → I) {W A F : (I → Spin N) → ℝ} (hW : Continuous W)
    (hA : Continuous A) (hF : Continuous F) (hs : Steady h ι fun σ => W σ - A σ) :
    mean W (cond h ι A F) = mean W F := by
  have hi := integral_cond h ι (V := ℝ) hW hA hF hs
  simp only [smul_eq_mul] at hi
  rw [mean, mean]
  simp only [mul_comm _ (Real.exp _)]
  rw [hi]

theorem mean_mono' {W F G : (I → Spin N) → ℝ} (hW : Continuous W) (hF : Continuous F)
    (hG : Continuous G) (hh : ∀ σ, F σ ≤ G σ) : mean W F ≤ mean W G := by
  have ic {f : (I → Spin N) → ℝ} (hf : Continuous f) : Integrable f (prior I N) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  exact div_le_div_of_nonneg_right (integral_mono (ic (hF.mul hW.rexp)) (ic (hG.mul hW.rexp))
    fun σ => mul_le_mul_of_nonneg_right (hh σ) (Real.exp_pos _).le) (LeeYang.partition_pos hW).le

theorem mean_const' {W : (I → Spin N) → ℝ} (hW : Continuous W) (c : ℝ) :
    mean W (fun _ => c) = c := by
  rw [mean, integral_const_mul]
  exact mul_div_cancel_right₀ _ (LeeYang.partition_pos hW).ne'

omit [Fintype I] in
theorem flow_aim (h : i ≠ j) (a : E → ℝ) (σ : I → Spin N) (z : I → Circle) :
    flow u v J i j a (aim h σ z) =
      ∑ e, strength u v J i j σ e * -a e * XY.im (z (u e) / z (v e)) := by
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [wedge_aim, strength]
  ring

/-- The conditional average of the exponential of the current over all angles. -/
theorem cond_exp_flow_le (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (a : E → ℝ) (σ : I → Spin N) :
    cond h id (exchange u v J) (fun σ => Real.exp (flow u v J i j a σ)) σ ≤
      Real.exp (∑ e, J e * a e ^ 2 / 2) := by
  have hA := strength_nonneg (i := i) (j := j) u v hJ σ
  have hZ : 0 < ∫ z, graphWeight u v (strength u v J i j σ) z ∂XY.product I :=
    integral_exp_pos ((continuous_graphWeight u v _).integrable_of_hasCompactSupport
      (.of_compactSpace _))
  rw [cond_all_eq, LayerBridge.Twist.average, div_le_iff₀ hZ]
  have ht := integral_tilt_le u v hA (fun e => -a e)
  simp only [flow_aim, mul_comm (Real.exp _) (graphWeight _ _ _ _)]
  refine ht.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (Finset.sum_le_sum fun e _ => ?_)) hZ.le)
  rw [neg_sq]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (strength_le u v h hJ σ e) (sq_nonneg _)) zero_le_two

theorem mean_exp_flow_le (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (a : E → ℝ) :
    mean (exchange (N := N) u v J) (fun σ => Real.exp (flow u v J i j a σ)) ≤
      Real.exp (∑ e, J e * a e ^ 2 / 2) := by
  have hW := continuous_exchange (N := N) u v J
  have hF := (continuous_flow (i := i) (j := j) u v J a).rexp
  rw [← mean_cond h (id : I → I) hW hW hF fun y σ => by simp]
  exact (mean_mono' hW (continuous_cond h _ hW hF) continuous_const
    (cond_exp_flow_le h hJ a)).trans_eq (mean_const' hW _)

/-- The normalized law of a finite graph. -/
def graphLaw (W : (I → Spin N) → ℝ) : Measure (I → Spin N) := (prior I N).tilted W

theorem mean_eq_integral (W F : (I → Spin N) → ℝ) : mean W F = ∫ σ, F σ ∂graphLaw W := by
  rw [graphLaw, integral_tilted, mean, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  rw [smul_eq_mul, partition]
  ring

theorem graphLaw_probability {W : (I → Spin N) → ℝ} (hW : Continuous W) :
    IsProbabilityMeasure (graphLaw W) :=
  isProbabilityMeasure_tilted (hW.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))

omit [Fintype I] in
theorem flow_smul (t : ℝ) (a : E → ℝ) (σ : I → Spin N) :
    flow u v J i j (fun e => t * a e) σ = t * flow u v J i j a σ := by
  rw [flow, flow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

theorem mean_flow_sq_le (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (a : E → ℝ) :
    mean (exchange (N := N) u v J) (fun σ => (flow u v J i j a σ)^2) ≤ ∑ e, J e * a e ^ 2 := by
  have hW := continuous_exchange (N := N) u v J
  have := graphLaw_probability hW
  rw [mean_eq_integral]
  refine second_moment_of_exponential_bound (continuous_flow u v J a)
    (Finset.sum_nonneg fun e _ => mul_nonneg (hJ e) (sq_nonneg _)) fun t => ?_
  have ht := mean_exp_flow_le (N := N) (i := i) (j := j) (u := u) (v := v) h hJ fun e => t * a e
  simp only [flow_smul] at ht
  rw [mean_eq_integral] at ht
  refine ht.trans_eq (congrArg Real.exp ?_)
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun e _ => by ring

theorem mean_flow_fourth_le (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (a : E → ℝ) :
    mean (exchange (N := N) u v J) (fun σ => (flow u v J i j a σ)^4) ≤
      48 * (∑ e, J e * a e ^ 2)^2 := by
  have hW := continuous_exchange (N := N) u v J
  have := graphLaw_probability hW
  rw [mean_eq_integral]
  have hm := even_moment_of_exponential_bound (ρ := graphLaw (exchange (N := N) u v J))
    (continuous_flow (i := i) (j := j) u v J a)
    (Finset.sum_nonneg fun e _ => mul_nonneg (hJ e) (sq_nonneg (a e))) (fun t => by
      have ht := mean_exp_flow_le (N := N) (i := i) (j := j) (u := u) (v := v) h hJ fun e => t * a e
      simp only [flow_smul] at ht
      rw [mean_eq_integral] at ht
      refine ht.trans_eq (congrArg Real.exp ?_)
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun e _ => by ring) 2
  refine hm.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have he : Real.exp (1/2) ≤ 2 := by
    have h1 := Real.exp_bound' (x := 1/2) (by norm_num) (by norm_num) (n := 2) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h1
    linarith
  norm_num [Nat.factorial]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle
end
