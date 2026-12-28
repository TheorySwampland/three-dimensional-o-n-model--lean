module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Unit

/-! A nonzero subsequential weak limit fixes the ratio to any
nonzero probe on the whole realizing sequence. Away from that
sequence the unit can be chosen comparable to the box unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Cluster

open Critical NonGaussian Filter MeasureTheory Scaling
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2} {p : RealTest}

/-- Every extracted probe limit has variance one, hence all the
possible scale factors equal the same limiting standard deviation. -/
theorem probe_factor (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (hp : p ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ Tendsto (fun i => (z (a i)).val * probeNorm ν S p (a i)) atTop (𝓝 d) := by
  let d := Real.sqrt (∫ ω, (ω (componentTest 0 p)) ^ 2 ∂μ.toMeasure)
  have he (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) :
      0 < d ∧ ∃ g : ℕ → ℕ,
        Tendsto (fun i => (z (a (k (g i)))).val * probeNorm ν S p (a (k (g i)))) atTop (𝓝 d) := by
    have ha' : Vanishing (a ∘ k) := ha.comp hk
    obtain ⟨g,ρ,hg,hl,_,hv⟩ := probe_extract hν hS hp ha'
    obtain ⟨c,hc,he⟩ := ratio_on_mesh hS (probe_pos hν hS hp) (ha'.subseq hg)
      (w := z) ((h.comp hk).comp hg.tendsto_atTop) hμ hl.1 hv
    have hd : d = c.val := by
      unfold d
      rw [(he c).mpr rfl,second_map_smul,hv,mul_one,Real.sqrt_sq c.property.le]
    rw [hd]
    exact ⟨c.property,g,hc⟩
  exact ⟨d,(he id tendsto_id).1,tendsto_of_subseq_tendsto fun k hk => (he k hk).2⟩

theorem extension (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) :
    ∃ (w : Spacing → Spacing) (A B : ℝ), 0 < A ∧ 0 < B ∧
      (∀ᶠ i in atTop, w (a i) = z (a i)) ∧
      ∀ᶠ t : Spacing in atBot,
        t.val ^ 3 * (w t).val ≤ A * Critical.amplitude ν (meshRadius t) ∧
        Critical.amplitude ν (meshRadius t) ≤ B * t.val ^ 3 * (w t).val := by
  obtain ⟨d,hd,ht⟩ := probe_factor hν hS ha h hμ plateau_ne_zero
  obtain ⟨L,U,hL,hU,hc⟩ := probe_comparable hν hS plateau_ne_zero
  let r := min 1 (d/2)
  have hr : 0 < r := lt_min zero_lt_one (half_pos hd)
  let w (t : Spacing) :=
    if (z t).val * probeNorm ν S plateau t ∈ Set.Icc r (d+1)
      then z t else probeUnit ν S plateau t
  refine ⟨w,(d+1)/L,U/r,by positivity,by positivity,?_,?_⟩
  · filter_upwards [ht.eventually_const_le (half_lt_self hd),
      ht.eventually_le_const (lt_add_one d)] with i hi hi'
    exact ite_eq_left (show (z (a i)).val * probeNorm ν S plateau (a i) ∈ Set.Icc r (d+1) from
      ⟨(min_le_right ..).trans hi,hi'⟩)
  filter_upwards [hc,probe_pos hν hS plateau_ne_zero] with t hc' hp
  have hw : (w t).val * probeNorm ν S plateau t ∈ Set.Icc r (d+1) := by
    unfold w
    split
    · assumption
    simp only [probeUnit,dite_eq_left hp,inv_mul_cancel₀ hp.ne']
    exact ⟨min_le_left ..,le_add_of_nonneg_left hd.le⟩
  let hg := (NonGaussian.Mesh.input_of_free hν).positive.twoPoint_nonneg
  let V := (varianceUnit ν hg t).val
  have hv : 0 < V := (varianceUnit ν hg t).property
  have hw' := (w t).property
  have h₁ : (w t).val ≤ (d+1)/L * V := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hL]
    refine (mul_le_mul_of_nonneg_left hc'.1 hw'.le).trans ?_
    rw [mul_left_comm,mul_comm (d+1)]
    exact mul_le_mul_of_nonneg_left hw.2 hv.le
  have h₂ : V ≤ U/r * (w t).val := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    refine (mul_le_mul_of_nonneg_left hw.1 hv.le).trans ?_
    rw [mul_left_comm,mul_comm U]
    exact mul_le_mul_of_nonneg_left hc'.2 hw'.le
  rw [← cell_volume_mul_unit hg]
  have ht' := pow_pos t.property 3
  constructor
  · simpa only [V,mul_left_comm (t.val^3) ((d+1)/L)] using mul_le_mul_of_nonneg_left h₁ ht'.le
  simpa only [V,mul_left_comm (t.val^3) (U/r),mul_assoc] using mul_le_mul_of_nonneg_left h₂ ht'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Cluster
end
