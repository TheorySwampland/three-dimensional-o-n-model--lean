module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Definition
public import Mathlib.Topology.Algebra.Order.Field

/-! A finite partition of a ball into small windows. The sum of the windows is one fixed cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open Metric
open Height.Wave (Space)
open State (Window)

/-- The cutoff which is one on the ball of radius s and vanishes outside the ball of radius ρ. -/
def cut (s ρ : ℝ) (x : Space) : ℝ := min 1 (max 0 ((ρ-‖x‖)/(ρ-s)))

variable {s ρ δ : ℝ} {x : Space}

theorem cut_nonneg (s ρ : ℝ) (x : Space) : 0 ≤ cut s ρ x := le_min zero_le_one (le_max_left _ _)

theorem cut_le (s ρ : ℝ) (x : Space) : cut s ρ x ≤ 1 := min_le_left _ _

theorem cut_one (h : s < ρ) (hx : ‖x‖ ≤ s) : cut s ρ x = 1 := by
  refine min_eq_left (le_max_of_le_right ((one_le_div (sub_pos.mpr h)).mpr ?_))
  linarith only [hx]

theorem cut_zero (h : s < ρ) (hx : ρ ≤ ‖x‖) : cut s ρ x = 0 := by
  rw [cut,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr h).le)]
  exact min_eq_right zero_le_one

theorem cut_window (h : s < ρ) : Window (cut s ρ) ρ :=
  ⟨continuous_const.min (continuous_const.max ((continuous_const.sub continuous_norm).div_const _)),
    cut_nonneg s ρ,fun _ hx => cut_zero h hx.le⟩

/-- Windows of diameter at most 2δ whose sum is the cutoff. -/
theorem exists_cells (h : s < ρ) (hδ : 0 < δ) : ∃ (T : Finset Space) (χ : Space → Space → ℝ),
    (∀ p ∈ T, Window (χ p) ρ) ∧ (∀ x, ∑ p ∈ T, χ p x = cut s ρ x) ∧
      ∀ p ∈ T, ∀ x, χ p x ≠ 0 → ‖x-p‖ < δ := by
  classical
  obtain ⟨T,hT⟩ := (isCompact_closedBall (0:Space) ρ).elim_nhds_subcover
    (fun p => ball p (δ/2)) fun p _ => ball_mem_nhds p (half_pos hδ)
  let θ (p x : Space) : ℝ := max 0 (δ-‖x-p‖)
  let S (x : Space) : ℝ := max (δ/2) (∑ p ∈ T, θ p x)
  have cθ (p : Space) : Continuous (θ p) :=
    continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).norm)
  have cS : Continuous S := continuous_const.max (continuous_finsetSum _ fun p _ => cθ p)
  have pS (x : Space) : 0 < S x := (half_pos hδ).trans_le (le_max_left _ _)
  have pθ (p x : Space) : 0 ≤ θ p x := le_max_left _ _
  have hw := cut_window h
  refine ⟨T,fun p x => cut s ρ x * (θ p x / S x),fun p _ => ⟨?_,?_,?_⟩,fun x => ?_,fun p _ x hx => ?_⟩
  · exact hw.continuous.mul ((cθ p).div cS fun x => (pS x).ne')
  · exact fun x => mul_nonneg (hw.nonneg x) (div_nonneg (pθ p x) (pS x).le)
  · intro x hx
    change cut s ρ x * _ = 0
    rw [hw.outside x hx,zero_mul]
  · rw [← Finset.mul_sum,← Finset.sum_div]
    by_cases hx : ‖x‖ ≤ ρ
    · obtain ⟨p,hp,hq⟩ := Set.mem_iUnion₂.mp (hT.2 (show x ∈ closedBall (0:Space) ρ by simpa using hx))
      have hl : δ/2 ≤ ∑ p ∈ T, θ p x := by
        refine le_trans ?_ (Finset.single_le_sum (fun p _ => pθ p x) hp)
        rw [mem_ball,dist_eq_norm] at hq
        exact le_max_of_le_right (by linarith only [hq])
      rw [show S x = ∑ p ∈ T, θ p x from max_eq_right hl,div_self ((half_pos hδ).trans_le hl).ne',
        mul_one]
    · rw [hw.outside x (not_le.mp hx),zero_mul]
  · by_contra hn
    refine hx ?_
    change cut s ρ x * (max 0 (δ-‖x-p‖) / S x) = 0
    rw [max_eq_left (sub_nonpos.mpr (not_lt.mp hn)),zero_div,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
