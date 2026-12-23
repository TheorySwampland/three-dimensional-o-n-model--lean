module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Upper

/-! Sums over the grid of a profile near the moved centres. A continuous profile with compact support gives its integral, uniformly in the position. The cells reproduce the kernel at a fixed distance from the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open State State.Arrival
open Height.Wave (Space)
open scoped Topology
variable {U : Space → ℝ} {ζ Q f g : Space → ℝ} {ε δ r s τ : ℝ} {N : ℕ} {x y w : Space}

/-- The mass of one cell. -/
def cellMass (τ : ℝ) : ℝ := ∫ x, cell τ x

/-- The number of cells near a point, in units of the volume. -/
theorem count_near (hτ : 0 < τ) (hτ' : τ ≤ 1) (N : ℕ) (hr : 0 ≤ r) (x : Space) :
    cellMass τ * ∑ n ∈ box N, (if ‖x-grid τ n‖ ≤ r then (1:ℝ) else 0) ≤ (r+3)^3 * solid := by
  classical
  have hw := cell_window hτ
  have hi (n : Site) : Integrable (shift (grid τ n) (cell τ)) :=
    ((hw.moved (p := grid τ n) le_rfl le_rfl)).integrable
  have he (n : Site) : ∫ y, shift (grid τ n) (cell τ) y = cellMass τ :=
    integral_sub_right_eq_self (cell τ) (grid τ n)
  have hs : cellMass τ * ∑ n ∈ box N, (if ‖x-grid τ n‖ ≤ r then (1:ℝ) else 0) =
      ∫ y, ∑ n ∈ box N with ‖x-grid τ n‖ ≤ r, shift (grid τ n) (cell τ) y := by
    rw [integral_finsetSum _ fun n _ => hi n,Finset.sum_congr rfl fun n _ => he n,Finset.sum_const,
      nsmul_eq_mul,mul_comm,Finset.sum_boole]
  rw [hs,← solid_ball (by positivity) x,← one_mul (volume.real _),← smul_eq_mul,smul_eq_mul,mul_comm,
    ← smul_eq_mul,← setIntegral_const,← integral_indicator measurableSet_ball]
  refine integral_mono (integrable_finsetSum _ fun n _ => hi n)
    ((integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball) fun y => ?_
  by_cases hy : y ∈ Metric.ball x (r+3)
  · rw [Set.indicator_of_mem hy]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ =>
      hw.nonneg _).trans (cell_sum_le hτ N y)
  · rw [Set.indicator_of_notMem hy]
    refine (Finset.sum_eq_zero fun n hn => ?_).le
    have hn := (Finset.mem_filter.mp hn).2
    refine hw.outside _ ?_
    rw [Metric.mem_ball,dist_eq_norm,not_lt] at hy
    have := norm_sub_le_norm_sub_add_norm_sub y (grid τ n) x
    rw [norm_sub_rev (grid τ n) x] at this
    linarith

/-- The grid sum of a window is close to its integral, uniformly on a ball. -/
theorem grid_sum (hQ : Continuous Q) (hz : ∀ x, r < ‖x‖ → Q x = 0) (hr : 0 ≤ r) (hr' : r ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ N : ℕ, (10:ℝ) ≤ N*τ → ∀ x : Space, ‖x‖ ≤ 8 →
      |cellMass τ * ∑ n ∈ box N, Q (x-grid τ n) - ∫ y, Q y| ≤ δ := by
  have hs : HasCompactSupport Q := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:Space) r) fun x hx => by
      rw [mem_closedBall_zero_iff]
      by_contra hn
      exact hx (hz x (not_le.mp hn))
  have hu := hs.uniformContinuous_of_continuous hQ
  have hC : 0 < (r+3+3)^3 * solid := mul_pos (by positivity) solid_pos
  obtain ⟨β,hβ,hb⟩ := Metric.uniformContinuous_iff.mp hu (δ/((r+3+3)^3*solid)) (div_pos hδ hC)
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min 1 (β/2) by positivity)] with τ hτ N hN x hx
  have h₀ := hτ.1
  have h₁ := (hτ.2.trans_le (min_le_left ..)).le
  have h₂ : 2*τ < β := by linarith [hτ.2.trans_le (min_le_right 1 (β/2))]
  have hw := cell_window h₀
  have hsn (n : Site) (y : Space) : 0 ≤ shift (grid τ n) (cell τ) y := hw.nonneg _
  have hi : Integrable Q := hQ.integrable_of_hasCompactSupport hs
  have hc (n : Site) : Integrable fun y => shift (grid τ n) (cell τ) y * Q (x-y) := by
    obtain ⟨K,_,hK⟩ := (hw.moved (p := grid τ n) le_rfl le_rfl).capped
    refine (hi.comp_sub_left x).bdd_mul (c := K)
      (hw.moved (p := grid τ n) le_rfl le_rfl).continuous.aestronglyMeasurable (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (hsn n y)]
    exact hK y
  have hd (n : Site) : Integrable fun y => shift (grid τ n) (cell τ) y * Q (x-grid τ n) :=
    (hw.moved (p := grid τ n) le_rfl le_rfl).integrable.mul_const _
  have e₁ : ∫ y, Q y = ∑ n ∈ box N, ∫ y, shift (grid τ n) (cell τ) y * Q (x-y) := by
    rw [← integral_finsetSum _ fun n _ => hc n,← integral_sub_left_eq_self Q volume x]
    refine integral_congr_ae (.of_forall fun y => ?_)
    change Q (x-y) = ∑ n ∈ box N, shift (grid τ n) (cell τ) y * Q (x-y)
    rw [← Finset.sum_mul]
    by_cases hy : ‖x-y‖ ≤ r
    · have hyn : ‖y‖ ≤ N*τ := by
        have := norm_sub_norm_le y x
        rw [norm_sub_rev] at this
        linarith
      rw [cell_sum h₀ hyn,one_mul]
    · rw [hz _ (not_le.mp hy),mul_zero]
  have e₂ : cellMass τ * ∑ n ∈ box N, Q (x-grid τ n) =
      ∑ n ∈ box N, ∫ y, shift (grid τ n) (cell τ) y * Q (x-grid τ n) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_mul_const]
    exact congrArg (· * _) (integral_sub_right_eq_self (cell τ) (grid τ n)).symm
  rw [e₁,e₂,← Finset.sum_sub_distrib]
  have hn (n : Site) : |(∫ y, shift (grid τ n) (cell τ) y * Q (x-grid τ n)) -
      ∫ y, shift (grid τ n) (cell τ) y * Q (x-y)| ≤
        δ/((r+3+3)^3*solid) * (cellMass τ * if ‖x-grid τ n‖ ≤ r+3 then 1 else 0) := by
    rw [← integral_sub (hd n) (hc n)]
    split
    · rw [mul_one,← Real.norm_eq_abs,cellMass,← integral_sub_right_eq_self (cell τ) (grid τ n),
        ← integral_const_mul]
      refine norm_integral_le_of_norm_le ((hw.moved (p := grid τ n) le_rfl le_rfl).integrable.const_mul _)
        (.of_forall fun y => ?_)
      rw [← mul_sub,norm_mul,Real.norm_of_nonneg (hsn n y),mul_comm]
      by_cases h0 : shift (grid τ n) (cell τ) y = 0
      · change _ * cell τ (y-grid τ n) ≤ _ * cell τ (y-grid τ n)
        rw [show cell τ (y-grid τ n) = 0 from h0,mul_zero,mul_zero]
      refine mul_le_mul_of_nonneg_right ?_ (hw.nonneg _)
      have hy : ‖y-grid τ n‖ ≤ 2*τ := by
        by_contra! hh
        exact h0 (hw.outside _ hh)
      refine (hb (a := x-grid τ n) (b := x-y) ?_).le
      rw [dist_eq_norm,sub_sub_sub_cancel_left]
      exact hy.trans_lt h₂
    · rename_i hf
      rw [mul_zero,mul_zero]
      refine le_of_eq (abs_eq_zero.mpr (integral_eq_zero_of_ae (.of_forall fun y => ?_)))
      change shift (grid τ n) (cell τ) y * _ - shift (grid τ n) (cell τ) y * _ = 0
      by_cases hy : 2*τ < ‖y-grid τ n‖
      · rw [show shift (grid τ n) (cell τ) y = 0 from hw.outside _ hy,zero_mul,zero_mul,sub_zero]
      · have := norm_sub_le_norm_sub_add_norm_sub x y (grid τ n)
        rw [hz (x-grid τ n) (by linarith),hz (x-y) (by linarith)]
        simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n _ => hn n).trans ?_)
  rw [← Finset.mul_sum,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (count_near h₀ h₁ N (show 0 ≤ r+3 by positivity) x)
    (div_pos hδ hC).le).trans_eq ?_
  exact div_mul_cancel₀ _ hC.ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
