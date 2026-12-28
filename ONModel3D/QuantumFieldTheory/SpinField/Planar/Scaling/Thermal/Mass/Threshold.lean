module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Axis
import ONModel3D.StatisticalMechanics.ExternalField.Limit.Sum

/-! Positivity below the free susceptibility threshold, vanishing at the
threshold, and approach from the disordered side. All three statements
refer to the same homogeneous free-state correlation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian (betaChi)
open QFTInfra.LatticeMaximalCorrelation (exists_dist_eq_coord coord_le_dist_zero)
open scoped Topology

variable {β : ℝ}

/-- The axial inequality controls the full kernel with the sup norm on
the lattice. -/
theorem spinTwoPoint_le_exp (hβ : β ∈ Set.Ioc 0 betaChi) (x : Site) :
    spinTwoPoint (XY.freeState β) x ≤ Real.exp (-‖x‖ * m β) := by
  obtain ⟨i,hi⟩ := exists_dist_eq_coord x 0
  rw [dist_zero_right, Pi.zero_apply, Int.cast_zero, sub_zero, ← Int.cast_abs,
    Int.abs_eq_natAbs, Int.cast_natCast] at hi
  rw [hi]
  exact ((free_regular hβ).le_axial x i).trans (axial_le_exp hβ _)

theorem m_betaChi : m betaChi = 0 := by
  have hb : betaChi ∈ Set.Ioc 0 betaChi := ⟨NonGaussian.Threshold.betaChi_pos, le_rfl⟩
  refine le_antisymm (le_of_not_gt fun hm => ?_) (m_nonneg hb)
  apply NonGaussian.Threshold.state_at_chi.divergent
  refine Summable.of_nonneg_of_le (free_regular hb).nonneg (fun x => ?_)
    (ExternalField.Limit.summable_exp_length (show 0 < m betaChi / 3 by positivity))
  have hl : ExternalField.length x ≤ 3 * ‖x‖ := by
    refine (Finset.sum_le_card_nsmul _ _ ‖x‖ (fun i _ => ?_)).trans ?_
    · simpa only [dist_zero_right] using coord_le_dist_zero x i
    · simp [nsmul_eq_mul]
  refine (spinTwoPoint_le_exp hb x).trans (Real.exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left hl hm.le]

/-- A strict finite cut contracts each block. Sampling the axis at
multiples of `r + 2` places the endpoint strictly outside the last box. -/
theorem m_pos (hβ : β ∈ Set.Ioo 0 betaChi) : 0 < m β := by
  have hs : Summable (spinTwoPoint (XY.freeState β)) :=
    (Threshold.free_summable_iff hβ.1.le).mpr (NonGaussian.Threshold.betaChi_eq ▸ hβ.2)
  have hb : Critical.Cut.Bound β (XY.freeState β) := by
    rw [XY.freeState_eq_isotropic hβ.1.le (uniqueIsotropic_two hβ.1)]
    exact Threshold.isotropic_bound (by decide) hβ.1
  obtain ⟨r,hr⟩ := Critical.Cut.strict_ratio_of_summable hβ.1 hb.nonneg hs
  let θ := Critical.Cut.ratio β (XY.freeState β) r
  let q := r + 2
  have hq : 0 < q := Nat.succ_pos _
  have hblock (k : ℕ) (hk : 0 < k) : axial (XY.freeState β) (k * q) ≤ θ ^ k := by
    refine hb.block_decay hβ.1.le r k ?_
    intro hx
    have he := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx 0)).2
    rw [Pi.single_eq_same] at he
    exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self (r + 1)) hk).not_ge
      (Int.ofNat_le.mp he)
  have ht : 0 < θ := by
    have h := (free_axial_pos hβ.1 _).trans_le (hblock 1 zero_lt_one)
    rwa [pow_one] at h
  have hlim : Tendsto (fun k : ℕ => k * q) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hq) tendsto_id
  refine (div_pos (neg_pos.mpr (Real.log_neg ht hr)) (Nat.cast_pos.mpr hq)).trans_le ?_
  refine ge_of_tendsto ((tendsto_m (Set.Ioo_subset_Ioc_self hβ)).comp hlim) ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hl := Real.log_le_log (free_axial_pos hβ.1 _) (hblock k hk)
  rw [Real.log_pow] at hl
  simp only [Function.comp_apply, Nat.cast_mul]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg q)]

/-- For an approach from below, antitonicity gives the lower bound.
Each one-step logarithmic decrease gives a continuous upper bound. -/
theorem leftContinuous_m (hβ : β ∈ Set.Ioc 0 betaChi) :
    ContinuousWithinAt m (Set.Iic β) β := by
  have hside : ∀ᶠ b in 𝓝[≤] β, b ∈ Set.Ioc 0 betaChi ∧ b ≤ β := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hβ.1), self_mem_nhdsWithin]
      with b hb hb'
    exact ⟨⟨hb, le_trans hb' hβ.2⟩, hb'⟩
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · exact hside.mono fun _ h => ha.trans_le (m_antitoneOn_Ioc h.1 hβ h.2)
  obtain ⟨n,hn⟩ := exists_lt_of_ciInf_lt (f := logDrop β) ha
  have ht (j : ℕ) : Tendsto (fun b => Real.log (axial (XY.freeState b) j))
      (𝓝[≤] β) (𝓝 (Real.log (axial (XY.freeState β) j))) :=
    ((continuous_spinTwoPoint 2 (Pi.single 0 (j : ℤ))).continuousAt.tendsto.comp
      (XY.leftContinuous_freeState hβ.1).tendsto).log (free_axial_pos hβ.1 j).ne'
  filter_upwards [hside, ((ht n).sub (ht (n + 1))).eventually_lt_const hn] with b hb h
  exact (m_le_logDrop hb.1 n).trans_lt h

theorem tendsto_m_betaChi : Tendsto m (𝓝[≤] betaChi) (𝓝 0) := by
  rw [← m_betaChi]
  exact (leftContinuous_m ⟨NonGaussian.Threshold.betaChi_pos, le_rfl⟩).tendsto

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
