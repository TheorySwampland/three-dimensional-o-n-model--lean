module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Registered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! At a translated face the surface charge starts at the cell spacing.
Above this scale one enlarged physical ball controls the whole cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open QFTInfra.Foundation (Point radius)
open MeasureTheory Set Metric
open Atlas Atlas.Gap
open Network.Volume (center dist_center balls measurable_center)
open scoped ENNReal Topology

variable {z w : Atlas.Space} {A s r D : ℝ}
    {ι : Type} [Fintype ι] {p : ι → Atlas.Space} {a : ι → ℝ}
    {x : ι → Point 2} {t : ι → ℝ}

theorem extend_offset (hw : ‖w‖ = 1) (hA : 1 ≤ A) (hp : ∀ i, dist (p i) w ≤ A*s)
    (ha : ∀ i, 0 < a i) (hs : 0 < s) (hd : s ≤ D) :
    total p a D ≤ total p a s + (outerCost * A^3) * Real.log (D/s) := by
  have hD := hs.trans_le hd
  have hf := Atlas.Gap.integrable ha p D
  have hg : IntegrableOn (fun r : ℝ => r⁻¹) (Set.Ioc s D) :=
    ((continuousOn_id.inv₀ fun r (hr : r ∈ Set.Icc s D) =>
      (hs.trans_le hr.1).ne').integrableOn_Icc (μ := volume)).mono_set Set.Ioc_subset_Icc_self
  unfold total
  rw [← Set.Ioc_union_Ioc_eq_Ioc hs.le hd,setIntegral_union
    (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hf.mono_set (Set.Ioc_subset_Ioc_right hd)) (hf.mono_set (Set.Ioc_subset_Ioc_left hs.le)),
    ← integral_inv_of_pos hs hD,intervalIntegral.integral_of_le hd,← integral_const_mul]
  refine add_le_add le_rfl (setIntegral_mono_on (hf.mono_set (Set.Ioc_subset_Ioc_left hs.le))
    (hg.const_mul _) measurableSet_Ioc ?_)
  intro r hr
  have h := hs.trans hr.1
  have hu := le_mul_of_one_le_left h.le hA
  rw [density,div_le_iff₀ (by positivity)]
  refine ((mass_mono p a hu).trans (mass_upper hw (fun i => (hp i).trans
    (mul_le_mul_of_nonneg_left hr.1.le (zero_le_one.trans hA))) (h.trans_le hu))).trans_eq ?_
  rw [mul_pow]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! Only the sum of the center radius and the breadth enters the
Jacobian on a face. In these charts that sum is at most six. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open QFTInfra.Foundation (Point radius)
open MeasureTheory Set Metric
open Atlas Atlas.Gap
open Network.Volume (center dist_center balls measurable_center)
open scoped ENNReal Topology

variable {z w : Atlas.Space} {A s r D : ℝ}
    {ι : Type} [Fintype ι] {p : ι → Atlas.Space} {a : ι → ℝ}
    {x : ι → Point 2} {t : ι → ℝ}

theorem face_mass (hz : ‖z‖ = 1) (hx : ∀ i, QFTInfra.Foundation.radius (x i) ≤ 9/2)
    (ht : ∀ i, a i ≤ t i) (hr : r ≤ 3/2) :
    Network.Volume.mass x t r ≤ 1000 * Atlas.Gap.mass (chart z ∘ x) a r := by
  let U := Network.Volume.center ⁻¹' balls x t r
  have hm := Network.Volume.measurableSet_balls x t r
  have hU : MeasurableSet U := measurable_center hm
  have hv : volume U = volume (balls x t r) :=
    (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage hm.nullMeasurableSet
  unfold Network.Volume.mass
  rw [measureReal_def,← hv,show (1000:ℝ) = (1+3^2)^3 by norm_num]
  refine area_lower hz (cover_measurable ..) hU ?_ ?_
  · intro y hy
    obtain ⟨i,hi,hd⟩ := mem_iUnion.mp (show Network.Volume.center y ∈ balls x t r from hy)
    rw [mem_ball,dist_center] at hd
    exact mem_iUnion.mpr ⟨i,(ht i).trans hi,(chart_short ..).trans_lt hd⟩
  intro y hy
  obtain ⟨i,_,hd⟩ := mem_iUnion.mp (show Network.Volume.center y ∈ balls x t r from hy)
  have h := dist_triangle (Network.Volume.center y) (Network.Volume.center (x i)) (Network.Volume.center 0)
  rw [mem_ball,dist_center] at hd
  simp only [dist_center,sub_zero] at h
  linarith only [hr,hd,h,hx i]

theorem face_area (hz : ‖z‖ = 1) (hx : ∀ i, QFTInfra.Foundation.radius (x i) ≤ 9/2)
    (ha : ∀ i, 0 < a i) (ht : ∀ i, a i ≤ t i) (hD : D ≤ 3/2) :
    Network.Volume.omega x t D ≤ 1000 * total (chart z ∘ x) a D := by
  rw [total,← integral_const_mul]
  refine setIntegral_mono_on (Network.Volume.integrable x t D (fun i => (ha i).trans_le (ht i)))
    ((Atlas.Gap.integrable ha _ D).const_mul _) measurableSet_Ioc fun r hr => ?_
  rw [Network.Volume.density,density,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (face_mass hz hx ht (hr.2.trans hD)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! Away from the projection pole all slopes exceed seven
sixteenths. This gives one comparison of the chart and cap widths. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open Atlas.Gap (outerCost)
variable {z w : Atlas.Space} {s B A d : ℝ} {g : Graph}
    (hc : g.Cap B (A*s) w) (hf : 1 ≤ dist w (-z)) (ht : A*s ≤ 1/8)

include hc hf ht in
theorem pole_margin (i : Fin g.word.1) : 7/8 ≤ dist (g.point i) (-z) := by
  have he := dist_triangle w (g.point i) (-z)
  rw [dist_comm w (g.point i)] at he
  linarith only [he,(hc i).1,hf,ht]

include hc hf ht in
theorem pole_safe : g.Safe B z :=
  fun i => ((hc i).2.trans ht).trans ((by norm_num : (1:ℝ)/8 ≤ 7/8).trans
    (pole_margin hc hf ht i))

include hc hf ht in
theorem slope_lb (hz : ‖z‖ = 1) (hB : 1 ≤ B) (i : Fin g.word.1) :
    7/16 ≤ g.slope z i := by
  have he := pole_margin hc hf ht i
  rw [(pole_safe hc hf ht).pole_distance hB hz] at he
  linarith

include hc hf ht in
theorem slopes (hz : ‖z‖ = 1) (hB : 1 ≤ B) (i j : Fin g.word.1) :
    1 ≤ 6*(g.slope z i*g.slope z j) := by
  have he := mul_le_mul (slope_lb hc hf ht hz hB i) (slope_lb hc hf ht hz hB j)
    (by norm_num) (g.slope_pos _ _).le
  linarith only [he]

include hc hf ht in
theorem face_radius (hz : ‖z‖ = 1) (hB : 1 ≤ B) (i : Fin g.word.1) :
    QFTInfra.Foundation.radius ((g.place z).2 i).center ≤ 9/2 := by
  have hu := slopes hc hf ht hz hB i i
  rw [← sq,g.slope_sq] at hu
  have hv := mul_le_mul_of_nonneg_right hu
    (show 0 ≤ 4 + QFTInfra.Foundation.radius ((g.place z).2 i).center^2 by positivity)
  rw [mul_assoc,Atlas.unit_eq] at hv
  apply (sq_le_sq₀ (show 0 ≤ QFTInfra.Foundation.radius ((g.place z).2 i).center from Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 9/2)).mp
  linarith only [hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end
