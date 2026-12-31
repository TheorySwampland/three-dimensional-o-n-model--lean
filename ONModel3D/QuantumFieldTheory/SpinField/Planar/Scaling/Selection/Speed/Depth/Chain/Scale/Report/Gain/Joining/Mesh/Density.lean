module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh.Riemann
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Extend convergence from continuous tests to arbitrary integrable
weights. This includes almost every slice of a locally integrable
two-point kernel after a fixed compact cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh

open Finset MeasureTheory Critical Filter
open QFTInfra.Foundation (Point)
open Recovery.Layer.Match.Pack (Probe)
open scoped Classical Topology

variable {ψ f : RealTest} {Q : FieldLaw 2} {M : ℕ}

def error (ψ f : RealTest) (M n : ℕ) : RealTest := patch M n ψ f - f

theorem compact (hψ : Probe Q ψ) (hf : ∀ x ∈ tsupport ⇑f, ‖x‖ ≤ (M:ℝ)) (n : ℕ) :
    HasCompactSupport ⇑(error ψ f M n) := by
  refine .of_support_subset_isCompact (isCompact_closedBall 0 ((M:ℝ)+1)) (fun x hx => ?_)
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hx (patch_outside hψ hf h)

theorem continuous_test (hψ : Probe Q ψ) (hs : HasCompactSupport ⇑f)
    (hf : ∀ x ∈ tsupport ⇑f, ‖x‖ ≤ (M:ℝ)) {g : Point 2 → ℝ} (hg : Continuous g) :
    Tendsto (fun n => ∫ x, g x * error ψ f M n x) atTop (𝓝 0) := by
  have h₀ := (riemann hψ hs hf hg).sub_const (∫ x, f x * g x)
  rw [sub_self] at h₀
  refine h₀.congr' (.of_forall fun n => ?_)
  have h₁ : Integrable (fun x => f x*g x) :=
    (f.continuous.mul hg).integrable_of_hasCompactSupport hs.mul_right
  have h₂ : Integrable (fun x => error ψ f M n x * g x) :=
    ((error ψ f M n).continuous.mul hg).integrable_of_hasCompactSupport
      (compact hψ hf n).mul_right
  have he (x) : patch M n ψ f x * g x = error ψ f M n x * g x + f x * g x := by
    change _ = (patch M n ψ f x-f x)*g x+_
    rw [sub_mul,sub_add_cancel]
  simp_rw [he]
  rw [integral_add h₂ h₁,add_sub_cancel_right]
  exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)

theorem weak (hψ : Probe Q ψ) (hs : HasCompactSupport ⇑f)
    (hf : ∀ x ∈ tsupport ⇑f, ‖x‖ ≤ (M:ℝ)) {g : Point 2 → ℝ} (hg : Integrable g) :
    Tendsto (fun n => ∫ x, g x * error ψ f M n x) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := patch_bound hψ hs
  have hc : 0 < C+1 := by positivity
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨u,hu,hui⟩ := hg.exists_boundedContinuous_integral_sub_le (div_pos (half_pos hε) hc)
  filter_upwards [Metric.tendsto_nhds.mp (continuous_test hψ hs hf u.continuous) _ (half_pos hε)]
    with n hn
  have h₀ (x) : ‖error ψ f M n x‖ ≤ C+1 :=
    (Real.norm_eq_abs _).le.trans ((hb M n x).trans (le_add_of_nonneg_right zero_le_one))
  have h₁ (v : Point 2 → ℝ) (hv : Integrable v) :
      Integrable (fun x => v x * error ψ f M n x) :=
    hv.mul_bdd (error ψ f M n).continuous.aestronglyMeasurable (.of_forall h₀)
  refine (dist_triangle _ _ _).trans_lt (lt_of_lt_of_eq (add_lt_add_of_le_of_lt ?_ hn)
    (add_halves ε))
  rw [Real.dist_eq,← integral_sub (h₁ _ hg) (h₁ _ hui)]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    ((h₁ _ hg).sub (h₁ _ hui)).abs ((hg.sub hui).norm.mul_const (C+1)) (fun x => ?_)).trans ?_)
  · rw [Pi.sub_apply,Pi.sub_apply,← sub_mul,abs_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).ge.trans (h₀ x)) (abs_nonneg _)
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right hu hc.le).trans_eq (div_mul_cancel₀ _ hc.ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh
end
