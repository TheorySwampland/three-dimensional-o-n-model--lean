module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Riemann
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Cell.Average

/-! Uniform control of the change of the magnetic weights on the lattice.
The test is jointly continuous in the cell width and the positions, with a
single compact support for the smoothed and unsmoothed measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Cell

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open ContactGrid

variable {m : ℕ} {a : ℕ → Spacing} {L : Set (Config 2 m)}
    {X : ℕ → (Fin m → Site) → ℝ} {F : ℝ → Config 2 m → ℝ}

theorem tendsto_weight_delta (ha : Vanishing a) (hL : IsCompact L)
    (hF : Continuous F.uncurry) :
    Tendsto (fun q : ℕ × (Fin m → Site) =>
      F (a q.1).val (position (a q.1) ∘ q.2) - F 0 (position (a q.1) ∘ q.2))
      (meshFilter a L) (𝓝 0) := by
  have hc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hL
  have hu := hc.uniformContinuousOn_of_continuous hF.continuousOn
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_meshFilter.mpr ?_
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  filter_upwards [ha.eventually (gt_mem_nhds hδ), ha.eventually (gt_mem_nhds one_pos)]
    with k hk hb x hx
  let y := position (a k) ∘ x
  have hdist : dist ((a k).val, y) ((0 : ℝ), y) < δ := by
    rw [Prod.dist_eq, dist_zero_right, Real.norm_of_nonneg (a k).property.le,
      dist_self, max_lt_iff]
    exact ⟨hk, hδ⟩
  have e := hd (x := ((a k).val, y)) ⟨⟨(a k).property.le, hb.le⟩, hx⟩
    (y := (0, y)) ⟨⟨le_rfl, zero_le_one⟩, hx⟩ hdist
  rw [dist_zero_right, ← dist_eq_norm]
  exact e

private theorem tendsto_grid_zero (ha : Vanishing a) (hL : IsCompact L)
    (hs : ∀ k x, position (a k) ∘ x ∉ L → X k x = 0)
    (ht : Tendsto (fun q : ℕ × (Fin m → Site) => X q.1 q.2)
      (meshFilter a L) (𝓝 0)) :
    Tendsto (fun k => ∑' x, (a k).val ^ (3 * m) * X k x) atTop (𝓝 0) := by
  obtain ⟨R, hR, hl⟩ := hL.isBounded.exists_pos_norm_le
  let b : ContDiffBump (0 : Config 2 m) := ⟨R, R + 1, hR, lt_add_one R⟩
  have he (k : ℕ) : gridSum (a k) b (X k) = ∑' x, (a k).val ^ (3 * m) * X k x := by
    refine tsum_congr fun x => ?_
    by_cases hx : position (a k) ∘ x ∈ L
    · rw [b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hl _ hx), one_mul]
    · rw [hs k x hx, mul_zero]
  obtain ⟨M, hM⟩ := (tendsto_sample ha b.continuous.norm b.hasCompactSupport.norm).bddAbove_range
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (|M| + 1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_meshFilter.mp (Metric.tendsto_nhds.mp ht δ hd)]
    with k hk
  have hbound (x) (_ : position (a k) ∘ x ∈ tsupport b) :
      |X k x - 0| ≤ δ := by
    by_cases hx : position (a k) ∘ x ∈ L
    · simpa only [Real.dist_eq] using (hk x hx).le
    · simpa only [hs _ _ hx, sub_zero, abs_zero] using hd.le
  have hz : gridSum (a k) b (fun _ => 0) = 0 := by simp [gridSum]
  have hh := gridSum_error (Y := fun _ => 0) (a k) b.hasCompactSupport hbound
  rw [hz, sub_zero, he] at hh
  rw [dist_zero_right]
  refine lt_of_le_of_lt hh ?_
  have hu := lt_of_le_of_lt ((hM (Set.mem_range_self k)).trans (le_abs_self M))
    (lt_add_one |M|)
  exact (mul_lt_mul_of_pos_right hu hd).trans_eq (mul_div_cancel₀ _ (by positivity))

/-- The change from a point value to its cell average contributes a vanishing
error to a grid sum against any kernel bounded on the enlarged support. -/
theorem tendsto_grid_delta (ha : Vanishing a) (hL : IsCompact L)
    (hF : Continuous F.uncurry) (hs : ∀ r, tsupport (F r) ⊆ L)
    (hX : IsBoundedUnder (· ≤ ·) (meshFilter a L) (norm ∘ fun q : ℕ × (Fin m → Site) =>
      X q.1 q.2)) :
    Tendsto (fun k => gridSum (a k) (F (a k).val) (X k) - gridSum (a k) (F 0) (X k))
      atTop (𝓝 0) := by
  let Y (k : ℕ) (x : Fin m → Site) :=
    (F (a k).val (position (a k) ∘ x) - F 0 (position (a k) ∘ x)) * X k x
  have hy (k : ℕ) (x : Fin m → Site) (hx : position (a k) ∘ x ∉ L) : Y k x = 0 := by
    have he (r : ℝ) : F r (position (a k) ∘ x) = 0 :=
      image_eq_zero_of_notMem_tsupport (mt (@hs r _) hx)
    simp only [Y, he, sub_self, zero_mul]
  have hc (r : ℝ) : HasCompactSupport (F r) :=
    hL.of_isClosed_subset (isClosed_tsupport _) (hs _)
  have ht := (tendsto_weight_delta ha hL hF).zero_mul_isBoundedUnder_le hX
  refine (tendsto_grid_zero ha hL hy ht).congr' (Eventually.of_forall fun k => ?_)
  dsimp only [gridSum, Y]
  rw [← (summable_weight (a k) (hc _) _).tsum_sub
    (summable_weight (a k) (hc _) _)]
  refine tsum_congr fun x => ?_
  rw [sub_mul, mul_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Cell
end
