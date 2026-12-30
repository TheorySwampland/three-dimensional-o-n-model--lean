module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Output
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Pointwise convergence of marked coefficients with a strict geometric margin controls all the partial sums at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Filter
open scoped Topology

variable {X E Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y]
    {r q : ℝ}

private theorem summable_weight (hr : 0 < r) (hq : r < q) (C : ℝ) :
    Summable (fun n : ℕ => (q^(n+1))⁻¹ * (C*r^n)) := by
  have h := hr.trans hq
  refine ((summable_geometric_of_lt_one (div_pos hr h).le
    ((div_lt_one h).mpr hq)).mul_left (C/q)).congr fun n => ?_
  rw [pow_succ,div_pow,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

theorem Decay.controlled {H : ℕ → X →L[ℝ] E} (h : Decay r H) (hr : 0 < r) (hq : r < q) :
    Controlled q H := by
  have hp := hr.trans hq
  obtain ⟨C,hC,h⟩ := h
  have hs := summable_weight hr hq C
  refine ⟨∑' n : ℕ, (q^(n+1))⁻¹ * (C*r^n),tsum_nonneg (fun n => by positivity),fun n => ?_⟩
  refine le_trans (Finset.sum_le_sum ?_) (hs.sum_le_tsum (Finset.range n) fun _ _ => by positivity)
  exact fun j _ => mul_le_mul_of_nonneg_left (h j) (by positivity)

variable {I : Type*} {l : Filter I}

/-- At one fixed spectral rate all new coefficients tend to their
reference values, uniformly dominated on a smaller rate. -/
structure Approaches (l : Filter I) (r : ℝ) (H : I → ℕ → Y) (H₀ : ℕ → Y) : Prop where
  point : ∀ j, Tendsto (fun i => H i j) l (𝓝 (H₀ j))
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ∀ j, ‖H i j - H₀ j‖ ≤ C * r^j

theorem Approaches.small {H : I → ℕ → X →L[ℝ] E} {H₀ : ℕ → X →L[ℝ] E}
    (h : Approaches l r H H₀) (hr : 0 < r) (hq : r < q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ n, cost q (H i-H₀) n ≤ ε := by
  have hp := hr.trans hq
  obtain ⟨C,_,hc⟩ := h.bound
  let g (i : I) (n : ℕ) := (q^(n+1))⁻¹ * ‖H i n - H₀ n‖
  have hg (i n) : 0 ≤ g i n := by unfold g; positivity
  have hb : ∀ᶠ i in l, ∀ n, ‖g i n‖ ≤ (q^(n+1))⁻¹ * (C*r^n) := by
    filter_upwards [hc] with i hi n
    rw [Real.norm_of_nonneg (hg i n)]
    exact mul_le_mul_of_nonneg_left (hi n) (by positivity)
  have ht (n) : Tendsto (fun i => g i n) l (𝓝 (0:ℝ)) := by
    have ht₀ : Tendsto (fun _ : I => H₀ n) l (𝓝 (H₀ n)) := tendsto_const_nhds
    simpa only [g,sub_self,norm_zero,mul_zero] using
      (((h.point n).sub ht₀).norm.const_mul ((q^(n+1))⁻¹))
  have hs := summable_weight hr hq C
  have ha : Tendsto (fun i => ∑' n, g i n) l (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hs ht hb
  filter_upwards [ha.eventually (gt_mem_nhds hε),hb] with i hi hi' n
  exact ((Summable.of_norm_bounded hs hi').sum_le_tsum (Finset.range n)
    (fun j _ => hg i j)).trans hi.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
