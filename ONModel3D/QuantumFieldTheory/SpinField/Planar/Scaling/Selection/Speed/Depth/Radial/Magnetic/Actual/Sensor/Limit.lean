module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Response
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Positivity

/-! A two-sided sequence approaching a constant gives the stationary
reading. Both tails are controlled before taking the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor

open Filter Finset Real
open scoped Topology

variable {E X σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter σ} {K : σ → ℕ} {γ c C B : ℝ}
    {J : σ → ℕ → ℕ → E →L[ℝ] X} {H : ℕ → ℕ → E →L[ℝ] X}
    [CompleteSpace X]

omit [NormedSpace ℝ X] in
theorem partial_limit {f : σ → ℕ → X} {g : ℕ → X} {d : ℕ → ℝ}
    (hd : ∀ k, 0 ≤ d k) (hs : Summable d) (hk : Tendsto K l atTop)
    (ht : ∀ k, Tendsto (fun s => f s k) l (𝓝 (g k)))
    (hb : ∀ᶠ s in l, ∀ k < K s, ‖f s k‖ ≤ d k) :
    Tendsto (fun s => ∑ k ∈ range (K s), f s k) l (𝓝 (∑' k, g k)) := by
  let F (s : σ) (k : ℕ) := if k < K s then f s k else 0
  have he (s : σ) : ∑' k, F s k = ∑ k ∈ range (K s), f s k := by
    rw [tsum_eq_sum (s := range (K s)) fun k h => ite_eq_right fun a => h (mem_range.mpr a)]
    exact sum_congr rfl fun k h => ite_eq_left (mem_range.mp h)
  simp_rw [← he]
  refine tendsto_tsum_of_dominated_convergence hs (fun k => (ht k).congr' ?_) ?_
  · filter_upwards [hk.eventually_gt_atTop k] with s hs using (ite_eq_left hs).symm
  filter_upwards [hb] with s hs k
  unfold F
  split_ifs with h
  · exact hs k h
  · rw [norm_zero]
    exact hd k

theorem Kernel.read (h : Kernel l K J H c C) (hγ : 0 ≤ γ) (hc : γ < c) (hB : 0 ≤ B)
    {b : σ → ℤ → E} {v : E}
    (hb : ∀ᶠ s in l, ∀ i : ℤ, i.natAbs ≤ K s → ‖b s i‖ ≤ B * exp (γ*i.natAbs))
    (ht : ∀ i : ℤ, Tendsto (fun s => b s i) l (𝓝 v)) :
    Tendsto (fun s => response (K s) (J s) (b s)) l (𝓝 (law H v)) := by
  have hr := sub_pos.mpr (ratio hc)
  have hC := h.pos
  let P := C * B * exp γ
  have hP : 0 ≤ P := by unfold P; positivity
  have hs := summable_geometric_of_lt_one (Real.exp_pos _).le (ratio hc)
  have he : ∀ᶠ s in l, ∀ j < K s, ∀ k < j+K s,
      ‖J s j k (b s ((j:ℤ)-1-k))‖ ≤ P * exp (-(c-γ))^j * exp (-(c-γ))^k := by
    filter_upwards [hb,h.bound] with s h₁ h₂ j hj k hk
    exact entry hγ hC hB (h₂ j hj k hk) (h₁ _ (by omega))
  refine partial_limit (fun _ => by positivity)
    (hs.mul_left (P * (1-exp (-(c-γ)))⁻¹)) h.growing (fun j => ?_) ?_
  · have hj : Tendsto (fun s => j + K s) l atTop :=
      tendsto_atTop_mono (fun _ => Nat.le_add_left _ j) h.growing
    refine partial_limit (fun _ => by positivity) (hs.mul_left (P * exp (-(c-γ))^j))
      hj (fun k => ?_) ?_
    · exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := X)).continuous.tendsto
        (H j k,v)).comp ((h.limit j k).prodMk_nhds (ht _))
    · filter_upwards [he,h.growing.eventually_gt_atTop j] with s h₁ h₂ using h₁ j h₂
  · filter_upwards [he] with s h₁ j hj
    rw [mul_right_comm]
    exact partial_bound (by positivity) hc _ (h₁ j hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor
end
