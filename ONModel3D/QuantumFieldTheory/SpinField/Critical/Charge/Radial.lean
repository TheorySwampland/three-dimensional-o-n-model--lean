module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.LineWeight
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Site

/-! Single-site moments from a bounded log-concave weight. The finite
degree reductions converge by dominated convergence on equal cells.
Endpoint values of the weight need not be continuous. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open Filter MeasureTheory Set
open scoped Topology

def radial (n : ℕ) (w : ℝ → ℝ) (j : ℕ) : ℝ :=
  ∫ x in Ico (0 : ℝ) 1, x^j * (1-x)^(n-j) * w x

variable {n j : ℕ} {w : ℝ → ℝ}

theorem LineWeight.reduced_limit (hw : LineWeight w) (hj : j ≤ n) :
    Tendsto (fun m => reducedSample n m (sampled (n+m) w) j) atTop (𝓝 (radial n w j)) := by
  let A (N l : ℕ) := fallingBasis n j N l * sampled N w l
  let F (m : ℕ) (x : ℝ) := A (n+m) (sample (n+m) x)
  have he (m : ℕ) : reducedSample n m (sampled (n+m) w) j =
      ∫ x in Ico (0 : ℝ) 1, F m x := by
    rw [reducedSample_sum hj]
    exact (integral_sample (n+m) (A (n+m))).symm
  obtain ⟨C,hC⟩ := hw.bounded
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_ (integrable_const _) ?_ ?_
  · exact fun m => ((measurable_of_countable (A (n+m))).comp
      (sample_measurable (n+m))).aestronglyMeasurable
  · intro m
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    have hu := fallingBasis_unit hj (sample_le hx (n+m))
    have ht := grid_unit (sample_le hx (n+m))
    have hn := hw.nonneg _ ht
    dsimp only [F,A,sampled]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hu.1 hn)]
    exact (mul_le_of_le_one_left hn hu.2).trans (hC _ ht)
  · filter_upwards [ae_restrict_mem measurableSet_Ico,hw.ae_continuous] with x hx hc
    have hN : Tendsto (fun m : ℕ => n+m) atTop atTop :=
      tendsto_atTop_mono (fun m => Nat.le_add_left m n) tendsto_id
    have hgrid := tendsto_sample hx.1
    have hbasis := tendsto_fallingBasis hgrid (sample_le hx) hj
    have hwlim := hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hgrid,Eventually.of_forall (fun N => grid_unit (sample_le hx N))⟩)
    exact (hbasis.mul hwlim).comp hN

theorem LineWeight.radial_integrable (hw : LineWeight w) (n j : ℕ) :
    IntegrableOn (fun x => x^j * (1-x)^(n-j) * w x) (Ico (0 : ℝ) 1) := by
  obtain ⟨C,hC⟩ := hw.bounded
  apply (integrable_const C).mono'
  · exact (((measurable_id.pow_const j).mul
      ((measurable_const.sub measurable_id).pow_const (n-j))).mul hw.measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    have h := Ico_subset_Icc_self hx
    have ht := sub_nonneg.mpr h.2
    have hb := hw.nonneg _ h
    have h0 := mul_nonneg (pow_nonneg h.1 j) (pow_nonneg ht (n-j))
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h0 hb)]
    exact (mul_le_of_le_one_left hb ((mul_le_of_le_one_left (pow_nonneg ht _)
      (pow_le_one₀ h.1 h.2)).trans (pow_le_one₀ ht (sub_le_self _ h.1)))).trans (hC _ h)

theorem LineWeight.radial_pos (hw : LineWeight w) (n j : ℕ) : 0 < radial n w j := by
  rw [radial]
  apply (integral_pos_iff_support_of_nonneg_ae _ (hw.radial_integrable n j)).mpr
  · rw [Measure.restrict_apply' measurableSet_Ico]
    refine (isOpen_interior.measure_pos volume hw.interior_pos).trans_le (measure_mono ?_)
    intro x hx
    have hm : x ∈ Ioo (0 : ℝ) 1 := by
      rw [← interior_Icc]
      exact interior_mono (show positivePart w ⊆ Icc (0 : ℝ) 1 from fun _ h => h.1) hx
    have hw' : 0 < w x := (interior_subset hx).2
    exact ⟨Function.mem_support.mpr (mul_pos
      (mul_pos (pow_pos hm.1 _) (pow_pos (sub_pos.mpr hm.2) _)) hw').ne',Ioo_subset_Ico_self hm⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    have h := Ico_subset_Icc_self hx
    exact mul_nonneg (mul_nonneg (pow_nonneg h.1 _) (pow_nonneg (sub_nonneg.mpr h.2) _))
      (hw.nonneg _ h)

theorem LineWeight.siteWeights (hw : LineWeight w) (n : ℕ) : SiteWeights n (radial n w) := by
  refine ⟨fun j _ => hw.radial_pos _ _,?_⟩
  intro j hj
  have hl (k : ℕ) (hk : k ≤ n) :
      Tendsto (fun m => binWeight n (reducedSample n m (sampled (n+m) w)) k) atTop
        (𝓝 (binWeight n (radial n w) k)) := (hw.reduced_limit hk).const_mul _
  apply le_of_tendsto_of_tendsto ((hl _ hj).mul (hl j (by omega))) ((hl (j+1) (by omega)).pow 2)
  exact Eventually.of_forall fun m =>
    ((hw.discrete (n+m)).reducedSample (n := n) (m := m)).adjacent _ hj

theorem LineWeight.regular_site (hw : LineWeight w) {ι : Type} [DecidableEq ι] [Fintype ι]
    {X Y : Finset ι} (hd : Disjoint X Y) (hx : X.card = n) (hy : Y.card = n) :
    Regular n (polar X Y n 0 (radial n w)) :=
  Multi.regular_site hd hx hy (hw.siteWeights _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
