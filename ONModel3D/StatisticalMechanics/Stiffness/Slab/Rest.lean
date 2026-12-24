module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Zero
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Result

/-! The infimum of the normalized bulk pressure increase is its limit at zero angle
and the limit of the stiffness when the field is removed. A small field changes
the pressure by at most its strength per site, so the stiffness in the field
is a lower bound at every fixed angle, uniform-phase-diagram/ordering/slab.md,
statement after equation (1), and continuity/density-energy.md, equation (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open Filter
open FixedCenter.Large (bulkRate rate)
open FixedCenter.Large.Charge (rateBounded)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β h t : ℝ}


/-- The stiffness in a field against the pressure increase at zero field and a fixed angle. -/
theorem fieldStiffness_le_bulkRate (h2 : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h)
    (ht : 0 < t) (ht1 : t ≤ 1) : fieldStiffness β i j h ≤ bulkRate β i j t + 4 * h / t^2 := by
  have hb := rateBounded hβ.le hij
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε3 : 0 < ε / 3 := by positivity
  have hex (r : ℕ) : ∃ m, r ≤ m ∧ fieldCurvature (N := N) β i j h (FixedCenter.Large.side m)
      (FixedCenter.Large.side r) / ((FixedCenter.Large.side m : ℝ) * (FixedCenter.Large.side r : ℝ)^2) ≤
        rate β i j (FixedCenter.Large.side r) t + 4 * h / t^2 + ε / 3 := by
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (eventually_fieldCurvature_le (N := N) (i := i) (j := j)
      hβ.le hij hh.le ht (FixedCenter.Large.side r) hε3)
    obtain ⟨m, hm, hr⟩ := ((FixedCenter.Large.tendsto_side.eventually_ge_atTop (m₀ + 2)).and
      (eventually_ge_atTop r)).exists
    refine ⟨m, hr, ?_⟩
    have hg : ∀ (L : ℕ) [NeZero L], m₀ + 2 ≤ L →
        fieldCurvature (N := N) β i j h L (FixedCenter.Large.side r) /
          ((L : ℝ) * (FixedCenter.Large.side r : ℝ)^2) ≤
            rate β i j (FixedCenter.Large.side r) t + 4 * h / t^2 + ε / 3 := by
      intro L hL hle
      obtain ⟨q, rfl⟩ : ∃ q, L = q + 2 := ⟨L - 2, by omega⟩
      have h1 := hm₀ q (by omega)
      push_cast
      exact h1
    exact hg _ hm
  choose κ hκ hr using hex
  have h1 := eventually_fieldCurvature_ge (N := N) (i := i) (j := j) h2 hij hβ hh κ hκ hε3
  have h3 : fieldStiffness β i j h - 4 * h / t^2 - 2 * (ε / 3) ≤ bulkRate β i j t := by
    refine le_limsup_of_frequently_le (Eventually.frequently (h1.mono fun r hr' => ?_))
      (hb.isBounded ht ht1)
    linarith only [hr', hr r]
  linarith only [h3, hε]

/-- The normalized pressure increase converges at zero angle to its infimum. -/
theorem tendsto_bulkRate_rest (h3 : 3 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j) (hβ : 0 < β) :
    Tendsto (bulkRate β i j) (𝓝[>] 0) (𝓝 (restStiffness β i j)) := by
  have h2 : 2 ≤ N.val := by omega
  obtain ⟨C, hC, hb⟩ := exists_slab_bound h3 h4 hij hβ
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    exact ha.trans_le (restStiffness_le hβ.le hij ht.1 ht.2)
  · obtain ⟨⟨s, hs, hs1⟩, hsa⟩ := exists_lt_of_ciInf_lt ha
    let e := a - bulkRate β i j s
    have he : 0 < e := sub_pos.mpr hsa
    let h := min 1 (e * s^2 / 16)
    have hh : 0 < h := lt_min one_pos (by positivity)
    have hh1 : h ≤ 1 := min_le_left _ _
    have h5 := fieldStiffness_le_bulkRate (N := N) h2 hij hβ hh hs hs1
    have h6 : 4 * h / s^2 ≤ e / 4 := by
      rw [div_le_iff₀ (pow_pos hs 2)]
      have h7 : h ≤ e * s^2 / 16 := min_le_right _ _
      linarith only [h7]
    have h7 : Tendsto (fun t : ℝ => C * (t / h) ^ (2/3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h8 : Continuous fun t : ℝ => C * (t / h) ^ (2/3 : ℝ) :=
        continuous_const.mul ((continuous_id.div_const h).rpow_const fun _ => .inr (by norm_num))
      simpa using (h8.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [Ioc_mem_nhdsGT hh, h7.eventually (gt_mem_nhds (show 0 < e / 4 by positivity))]
      with t ht h8
    have h9 := (hb t h ht.1 ht.2 hh1).2
    have h10 : a = bulkRate β i j s + e := (add_sub_cancel _ _).symm
    linarith only [h9, h5, h6, h8, h10, he]

/-- The stiffness in the field converges to the same value when the field is removed. -/
theorem tendsto_fieldStiffness_rest (h3 : 3 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j) (hβ : 0 < β) :
    Tendsto (fieldStiffness β i j) (𝓝[>] 0) (𝓝 (restStiffness β i j)) := by
  have h2 : 2 ≤ N.val := by omega
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
    exact ha.trans_le (restStiffness_le_field h3 h4 hij hβ hh.1 hh.2)
  · obtain ⟨⟨s, hs, hs1⟩, hsa⟩ := exists_lt_of_ciInf_lt ha
    have h5 : Tendsto (fun h : ℝ => bulkRate β i j s + 4 * h / s^2) (𝓝[>] 0)
        (𝓝 (bulkRate β i j s)) := by
      have h6 : Continuous fun h : ℝ => bulkRate β i j s + 4 * h / s^2 := by fun_prop
      simpa using (h6.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [h5.eventually (gt_mem_nhds hsa), self_mem_nhdsWithin] with h h6 hh
    exact (fieldStiffness_le_bulkRate (N := N) h2 hij hβ hh hs hs1).trans_lt h6

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
