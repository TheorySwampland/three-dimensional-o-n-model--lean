module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Left
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Endpoint

/-! The planar free divergence set agrees with the even-torus
divergence set. The original free definition includes zero inverse
temperature. See infrared/scale.md, lines 5–18, and os/vector/endpoint.md,
lines 5–15 and 164–172. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open Filter
open scoped Topology

variable {β : ℝ}

private theorem two_le : 2 ≤ (2:ℕ+).val := by decide

theorem freeDivergence_eq : freeDivergence = unbounded 2 := by
  ext β
  rw [freeDivergence_iff,unbounded_iff two_le]
  by_cases hb : 0 < β
  · rw [XY.freeState_eq_isotropic hb.le (uniqueIsotropic_two hb)]
  · simp [hb]

theorem betaStar_eq_betaChi : betaStar 2 = betaChi :=
  congrArg sInf freeDivergence_eq.symm

theorem betaChi_isLeast : IsLeast freeDivergence betaChi := by
  rw [freeDivergence_eq,← betaStar_eq_betaChi]
  exact betaStar_isLeast two_le

theorem freeDivergence_eq_Ici : freeDivergence = Set.Ici betaChi :=
  Set.Subset.antisymm betaChi_isLeast.2 (fun _ h => upward_free betaChi_isLeast.1 h)

theorem planar_lower : (4:ℝ)/11 < betaChi := by
  rw [← betaStar_eq_betaChi]
  exact lt_of_eq_of_lt (by change (4:ℝ)/11 = (2:ℝ)/(6-2/(2+2)); norm_num) (lower two_le)

theorem betaChi_le_critical : betaChi ≤ criticalBeta 2 :=
  betaStar_eq_betaChi ▸ betaStar_le_critical two_le

theorem betaChi_pos : 0 < betaChi := (by norm_num : (0:ℝ) < 4/11).trans planar_lower

theorem free_summable_iff (hb : 0 ≤ β) :
    Summable (spinTwoPoint (XY.freeState β)) ↔ β < betaChi := by
  have h : (0 ≤ β ∧ ¬ Summable (spinTwoPoint (XY.freeState β))) ↔ betaChi ≤ β :=
    Set.ext_iff.mp freeDivergence_eq_Ici β
  rw [and_iff_right hb] at h
  exact not_iff_not.mp (by rw [h,not_lt])

theorem planar_free_limit :
    Tendsto XY.freeState (𝓝[<] betaChi) (𝓝 (isotropicState 2 (betaStar 2))) := by
  rw [betaStar_eq_betaChi]
  exact tendsto_free_isotropic betaChi_pos (uniqueIsotropic_two betaChi_pos)

theorem free_susceptibility_left :
    Tendsto (fun b => ∑' x, spinTwoPoint (XY.freeState b) x) (𝓝[<] betaChi) atTop :=
  tendsto_free_susceptibility betaChi_pos betaChi_isLeast.1.2
    (fun _ hb hl => (free_summable_iff hb.le).mpr hl)

theorem planar_tendsto_of_le {ι : Type*} {l : Filter ι} {t : ι → ℝ} {a : ι → Side}
    (hb : betaChi ≤ β) (ht : Tendsto t l (𝓝 β)) (ha : Tendsto (fun i => (a i).val) l atTop) :
    Tendsto (fun i => chi 2 (t i) (a i)) l atTop := by
  have hu := upward_free betaChi_isLeast.1 hb
  rw [freeDivergence_eq,unbounded_iff two_le] at hu
  exact tendsto_chi_of_not_summable two_le hu.1 hu.2 ht ha

theorem planar_tendsto_of_lt {ι : Type*} {l : Filter ι} {t : ι → ℝ} {a : ι → Side}
    (hb : 0 < β) (hl : β < betaChi) (ht : Tendsto t l (𝓝 β))
    (ha : Tendsto (fun i => (a i).val) l atTop) :
    Tendsto (fun i => chi 2 (t i) (a i)) l (𝓝 (∑' x, spinTwoPoint (XY.freeState β) x)) := by
  rw [XY.freeState_eq_isotropic hb.le (uniqueIsotropic_two hb)]
  rw [← betaStar_eq_betaChi] at hl
  exact tendsto_chi_of_lt two_le hb hl ht ha

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
