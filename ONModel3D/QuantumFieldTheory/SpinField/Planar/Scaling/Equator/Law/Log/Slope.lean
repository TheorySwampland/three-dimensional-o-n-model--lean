module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Log.Interpolation

/-! Every intermediate power occurs as an actual long-interval logarithmic
slope. The inner radii can be chosen for any prescribed diverging sequence
of positive integer multipliers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law

open Critical MeasureTheory NonGaussian Orbit Filter
open scoped Topology

def longPowers (ν : ProbabilityMeasure (SpinConfiguration 2)) : Set ℝ :=
  {d | ∃ n N : ℕ → ℕ, Tendsto n atTop atTop ∧
    Tendsto (fun j => (N j : ℝ) / n j) atTop atTop ∧
    Tendsto (fun j => (Real.log (boxSum ν (N j)) - Real.log (boxSum ν (n j))) /
      Real.log ((N j : ℝ) / n j)) atTop (𝓝 d)}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {μ η : FieldLaw 2} {d : ℝ}

private theorem slope_bound {X Y k C : ℝ} (hx : 0 < X) (hy : 0 < Y) (hk : 1 < k)
    (hc : 1 ≤ C) (hl : k ^ d ≤ C * (Y / X)) (hu : Y / X ≤ C * k ^ d) :
    |(Real.log Y - Real.log X) / Real.log k - d| ≤ Real.log C / Real.log k := by
  have hc' := zero_lt_one.trans_le hc
  have hk' := zero_lt_one.trans hk
  have h₁ := Real.log_le_log (Real.rpow_pos_of_pos hk' d) hl
  have h₂ := Real.log_le_log (div_pos hy hx) hu
  rw [Real.log_rpow hk', Real.log_mul hc'.ne' (by positivity), Real.log_div hy.ne' hx.ne'] at h₁
  rw [Real.log_div hy.ne' hx.ne', Real.log_mul hc'.ne' (by positivity), Real.log_rpow hk'] at h₂
  have hp := Real.log_pos hk
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem intermediate_slope (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ fixed (clusterLaws ν S p) (timeAct p))
    (hη : η ∈ fixed (clusterLaws ν S p) (timeAct p))
    (hl : 3 - 2 * dimension p μ ≤ d) (hu : d ≤ 3 - 2 * dimension p η)
    {k : ℕ → ℕ} (hk : ∀ j, 0 < k j) (ht : Tendsto k atTop atTop) :
    ∃ n : ℕ → ℕ, (∀ j, 0 < n j) ∧ Tendsto n atTop atTop ∧
      Tendsto (fun j => (Real.log (boxSum ν (k j * n j)) - Real.log (boxSum ν (n j))) /
        Real.log (k j)) atTop (𝓝 d) := by
  obtain ⟨C, hc, hs⟩ := intermediate_box_sample hν hS hp
  choose n hn hb using fun j => frequently_atTop.mp (hs μ hμ η hη d hl hu (k j) (hk j)) (j + 1)
  refine ⟨n, fun j => (Nat.succ_pos j).trans_le (hn j),
    tendsto_atTop_mono (fun j => (Nat.le_succ _).trans (hn j)) tendsto_id, ?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun j => dist_nonneg) ?_ (hlog.const_div_atTop (Real.log C))
  filter_upwards [ht.eventually (eventually_gt_atTop 1)] with j hj
  rw [Real.dist_eq]
  exact slope_bound (Threshold.boxSum_pos hν _) (Threshold.boxSum_pos hν _)
    (Nat.one_lt_cast.mpr hj) hc (hb j).1 (hb j).2

theorem mem_longPowers (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ fixed (clusterLaws ν S p) (timeAct p))
    (hη : η ∈ fixed (clusterLaws ν S p) (timeAct p))
    (hl : 3 - 2 * dimension p μ ≤ d) (hu : d ≤ 3 - 2 * dimension p η) :
    d ∈ longPowers ν := by
  let k (j : ℕ) := j + 1
  have ht : Tendsto k atTop atTop := tendsto_atTop_mono Nat.le_succ tendsto_id
  obtain ⟨n, hn, hnt, hs⟩ := intermediate_slope hν hS hp hμ hη hl hu Nat.succ_pos ht
  have he (j : ℕ) : (↑(k j * n j) : ℝ) / n j = k j := by
    rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (hn j).ne')]
  refine ⟨n, fun j => k j * n j, hnt, ?_, ?_⟩
  · simp only [he]
    exact tendsto_natCast_atTop_atTop.comp ht
  · simp only [he]
    exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law
end
