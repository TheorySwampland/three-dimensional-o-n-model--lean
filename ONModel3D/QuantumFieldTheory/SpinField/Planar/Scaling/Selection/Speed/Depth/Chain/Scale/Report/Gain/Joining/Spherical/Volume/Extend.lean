module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Split

/-! Above a common containing radius there is only one ball to pay for at each scale. The rule also applies to the inner portion of a cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

namespace Gap

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p : ι → Space} {a : ι → ℝ}
  {q : ι' → Space} {c : ι' → ℝ} {D : ℝ}


open Network.Volume (center dist_center balls unitVolume unitVolume_pos)
variable {x : ι → Point 2} {t : ι → ℝ} {y : Point 2} {R : ℝ}

def outerCost := 64*unitVolume + 8*area.real univ

theorem outerCost_pos : 0 < outerCost :=
  add_pos_of_pos_of_nonneg (mul_pos (by norm_num) unitVolume_pos)
    (mul_nonneg (by norm_num) measureReal_nonneg)

omit [Fintype ι] in
theorem mass_upper (hz : ‖z‖ = 1) (hp : ∀ i, dist (p i) z ≤ r) (hr : 0 < r) :
    mass p a r ≤ outerCost * r^3 := by
  have hm : 0 ≤ area.real univ := measureReal_nonneg
  have hv := unitVolume_pos
  by_cases h : 2*r ≤ 1
  · have he : cover p a r ⊆ ball z (2*r) := by
      intro y hy
      obtain ⟨i,_,hi⟩ := mem_iUnion.mp hy
      rw [mem_ball]
      linarith only [mem_ball.mp hi,hp i,dist_triangle y (p i) z]
    refine ((measureReal_mono he).trans (ball_area hz (by positivity) h)).trans ?_
    unfold outerCost
    linarith only [mul_nonneg hm (pow_nonneg hr.le 3)]
  refine (measureReal_mono (subset_univ (cover p a r))).trans ?_
  unfold outerCost
  have ht := pow_le_pow_left₀ zero_le_one (not_le.mp h).le 3
  linarith only [mul_le_mul_of_nonneg_right ht hm,show 0 ≤ unitVolume*r^3 by positivity]

theorem extend (hz : ‖z‖ = 1) (hp : ∀ i, dist (p i) z ≤ R) (ha : ∀ i, 0 < a i)
    (hR : 0 < R) (hD : R ≤ D) :
    total p a D ≤ total p a R + outerCost * Real.log (D/R) := by
  have h₀ := hR.trans_le hD
  have hf := integrable ha p D
  have hg : IntegrableOn (fun r : ℝ => r⁻¹) (Ioc R D) :=
    ((continuousOn_id.inv₀ fun r (hr : r ∈ Icc R D) =>
      (hR.trans_le hr.1).ne').integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  unfold total
  rw [← Ioc_union_Ioc_eq_Ioc hR.le hD,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc (hf.mono_set (Ioc_subset_Ioc_right hD))
    (hf.mono_set (Ioc_subset_Ioc_left hR.le)),
    ← integral_inv_of_pos hR h₀,intervalIntegral.integral_of_le hD,← integral_const_mul]
  refine add_le_add le_rfl (setIntegral_mono_on (hf.mono_set (Ioc_subset_Ioc_left hR.le))
    (hg.const_mul _) measurableSet_Ioc ?_)
  intro r hr
  have h := hR.trans hr.1
  rw [density,div_le_iff₀ (by positivity)]
  exact (mass_upper hz (fun i => (hp i).trans hr.1.le) h).trans_eq (by field_simp)

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
