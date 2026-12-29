module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Energy.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Regular
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Powers
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.DenseHeat
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Equicontinuity
import Mathlib.Tactic.Positivity

/-! # The strong limit of the transfer filters on the regular space -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Ultra Filter Complex Set
open scoped Topology NNReal

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)] [∀ i, FiniteDimensional ℂ (E i)]
  {V : Ultrafilter ι} (A : ∀ i, E i →L[ℂ] E i) (hp : ∀ i, (A i).IsPositive)
  (hn : ∀ i, ‖A i‖ ≤ 1) {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hr' : Tendsto r V atTop)

include hr'
private theorem heat_error (odd : Bool) {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s)
    (x : Space V E) :
    let y := (Energy.motion A hp hn hr).evolution V ((s : ℂ) * I) x
    ‖operator V (filters A hp hn r odd κ) y - (if odd then (0 : ℂ) else 1) • y‖ ≤
      slope * (κ / s) * ‖x‖ := by
  let c : ℂ := if odd then 0 else 1
  let P := powers A hn r s
  let F := filters A hp hn r odd κ
  dsimp only
  rw [Energy.motion_power A hp hn hr hr' hs (X := P) (fun i => rfl)]
  refine (dense_vector V).induction_on (p := fun x =>
    ‖operator V F (operator V P x) - c • operator V P x‖ ≤ slope * (κ / s) * ‖x‖) x
    (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro a
  let b := act P a
  simp only [operator_vector]
  rw [← map_smul (vector V) c (act P a), ← map_sub (vector V)]
  change ‖vector V (act F b - c • b)‖ ≤ slope * (κ / s) * ‖vector V a‖
  apply le_of_tendsto_of_tendsto (norm_vector V _) ((((ratio_limit hκ hs).comp hr').const_mul slope).mul
    (norm_vector V a))
  refine .of_forall fun i => ?_
  let R := (Polynomial.aeval (A i) (test odd (order κ (r i))) - c • 1) *
    A i ^ Energy.ticks (r i) s
  change ‖R (a.val i)‖ ≤
    (slope * (((order κ (r i) : ℝ) + 1) / ((Energy.ticks (r i) s : ℝ) + 1))) * ‖a.val i‖
  have hR : ‖R‖ ≤ slope * (((order κ (r i) : ℝ) + 1) / ((Energy.ticks (r i) s : ℝ) + 1)) := by
    simpa only [R, test_one, c] using
      aeval_test_power_bound (A i) (hp i) (hn i) odd (order κ (r i)) (Energy.ticks (r i) s)
  exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))

private theorem tendsto_heat (odd : Bool) {s : ℝ} (hs : 0 < s) (x : Space V E) :
    let y := (Energy.motion A hp hn hr).evolution V ((s : ℂ) * I) x
    Tendsto (fun κ : ℝ => operator V (filters A hp hn r odd κ) y) (𝓝[>] 0)
      (𝓝 ((if odd then (0 : ℂ) else 1) • y)) := by
  dsimp only
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun κ : ℝ => slope * (κ / s) * ‖x‖) (.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with κ hκ
    exact heat_error A hp hn hr hr' odd hκ hs x
  · have hcont : ContinuousAt (fun κ : ℝ => slope * (κ / s) * ‖x‖) 0 := by fun_prop
    simpa only [zero_div, mul_zero, zero_mul] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- The even filter tends strongly to the identity on the regular space, and the odd
filter tends strongly to zero there. -/
theorem on_regular (odd : Bool) {x : Space V E} (hx : x ∈ (Energy.motion A hp hn hr).regular V) :
    Tendsto (fun κ : ℝ => operator V (filters A hp hn r odd κ) x) (𝓝[>] 0)
      (𝓝 ((if odd then (0 : ℂ) else 1) • x)) := by
  let D := Energy.motion A hp hn hr
  let T (κ : ℝ) := operator V (filters A hp hn r odd κ)
  let c : ℂ := if odd then 0 else 1
  let W : Set (Space V E) := {y | Tendsto (fun κ : ℝ => T κ y) (𝓝[>] 0) (𝓝 (c • y))}
  have hM : 0 ≤ 7 * (mass + 1) := by
    have hm := mass_pos
    positivity
  let M : ℝ≥0 := ⟨7 * (mass + 1), hM⟩
  have he : Equicontinuous (fun κ y => T κ y) := by
    refine (LipschitzWith.uniformEquicontinuous _ M (fun κ => ?_)).equicontinuous
    exact (T κ).lipschitzWith.weaken (show ‖T κ‖₊ ≤ M from norm_filters V A hp hn r odd κ)
  have hc : IsClosed W := he.isClosed_setOfPred_tendsto (continuous_const_smul c)
  have hsub : IsClosed {y : D.regular V | y.val ∈ W} :=
    hc.preimage (D.regular V).subtypeL.continuous
  exact (D.dense_heat V (s := 1) one_pos).induction_on
    (p := fun y : D.regular V => y.val ∈ W) ⟨x, hx⟩ hsub (by
      intro y
      change (D.dynamics V ((1 : ℂ) * I) y).val ∈ W
      rw [D.dynamics_apply V (by simp)]
      exact tendsto_heat A hp hn hr hr' odd one_pos y.val)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
