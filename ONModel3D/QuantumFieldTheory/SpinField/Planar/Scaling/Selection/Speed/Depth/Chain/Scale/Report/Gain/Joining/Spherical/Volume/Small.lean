module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Projection

/-! Comparison with the Euclidean scale-gap integral in a bounded chart. The radius of integration need not be the diameter of the configuration. -/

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


open Network.Volume (center dist_center balls measurable_center)

variable {x : ι → Point 2} {t : ι → ℝ} {K : ℝ}

theorem small_mass (hz : ‖z‖ = 1) (hx : ∀ i, radius (x i) ≤ K) (ht : ∀ i, a i ≤ t i)
    (hr : r ≤ K) :
    Network.Volume.mass x t r ≤ (1+K^2)^3 * mass (chart z ∘ x) a r := by
  let U := center ⁻¹' balls x t r
  have hm := Network.Volume.measurableSet_balls x t r
  have hU : MeasurableSet U := measurable_center hm
  have hv : volume U = volume (balls x t r) :=
    (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage hm.nullMeasurableSet
  unfold Network.Volume.mass
  rw [measureReal_def,← hv]
  refine area_lower hz (cover_measurable ..) hU ?_ ?_
  · intro y hy
    obtain ⟨i,hi,hd⟩ := mem_iUnion.mp (show center y ∈ balls x t r from hy)
    rw [mem_ball,dist_center] at hd
    exact mem_iUnion.mpr ⟨i,(ht i).trans hi,(chart_short ..).trans_lt hd⟩
  intro y hy
  obtain ⟨i,_,hd⟩ := mem_iUnion.mp (show center y ∈ balls x t r from hy)
  have h := dist_triangle (center y) (center (x i)) (center 0)
  rw [mem_ball,dist_center] at hd
  simp only [dist_center,sub_zero] at h
  linarith only [hr,hd,h,hx i]

theorem small (hz : ‖z‖ = 1) (hx : ∀ i, radius (x i) ≤ K) (ha : ∀ i, 0 < a i)
    (ht : ∀ i, a i ≤ t i) (hD : D ≤ K) :
    Network.Volume.omega x t D ≤ (1+K^2)^3 * total (chart z ∘ x) a D := by
  rw [total,← integral_const_mul]
  refine setIntegral_mono_on (Network.Volume.integrable x t D (fun i => (ha i).trans_le (ht i)))
    ((integrable ha _ D).const_mul _) measurableSet_Ioc fun r hr => ?_
  rw [Network.Volume.density,density,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (small_mass hz hx ht (hr.2.trans hD)) (by positivity)

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
