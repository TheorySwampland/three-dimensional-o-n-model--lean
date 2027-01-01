module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Ball

/-! Below unit chord length the volume is bounded below by a fixed multiple of the cube. One surviving label therefore pays a logarithm of its available scale range. -/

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

theorem lower_ball (hz : ‖z‖ = 1) (hr : 0 < r) (hr' : r ≤ 1) :
    r^3 * unitVolume ≤ 8 * area.real (ball z r) := by
  let U := center ⁻¹' ball (0 : Network.Volume.Space) r
  have hm : MeasurableSet U := Network.Volume.measurable_center measurableSet_ball
  have hu (y : Point 2) (hy : y ∈ U) : radius y < r := by
    change dist (center y) (center 0) < r at hy
    rwa [dist_center,sub_zero] at hy
  have ht : MapsTo (chart z) U (ball z r) := by
    intro y hy
    have he := chart_short z y 0
    rw [chart_zero hz,sub_zero] at he
    exact he.trans_lt (hu y hy)
  have h := area_lower (K := 1) hz measurableSet_ball hm ht
    (fun y hy => (hu y hy).le.trans (hr'.trans (by norm_num)))
  have hv : volume U = volume (ball (0 : Network.Volume.Space) r) :=
    (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage measurableSet_ball.nullMeasurableSet
  rw [measureReal_def,hv,← measureReal_def,Network.Volume.ball_volume _ hr] at h
  norm_num at h
  exact h

theorem log_lower (p : ι → Space) (ha : ∀ i, 0 < a i)
    (hR : 0 < R) (hR' : R ≤ 1) (i : ι) (hi : ‖p i‖ = 1) :
    unitVolume * Real.log (R / a i) ≤ 8 * total p a R := by
  rcases le_or_gt (a i) R with h|h
  · have hg : IntegrableOn (fun u : ℝ => u⁻¹) (Ioc (a i) R) :=
      ((continuousOn_id.inv₀ fun u (hu : u ∈ Icc (a i) R) =>
        (ha i |>.trans_le hu.1).ne').integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
    have he := integrable ha p R
    have hs : Ioc (a i) R ⊆ Ioc 0 R := Ioc_subset_Ioc_left (ha i).le
    rw [← integral_inv_of_pos (ha i) hR,intervalIntegral.integral_of_le h,← integral_const_mul,
      total,← integral_const_mul]
    refine (setIntegral_mono_on (hg.const_mul _) ((he.mono_set hs).const_mul 8)
      measurableSet_Ioc ?_).trans ?_
    · intro u hu
      have hp := (ha i).trans hu.1
      have hm : ball (p i) u ⊆ cover p a u :=
        fun _ hx => mem_iUnion.mpr ⟨i,hu.1.le,hx⟩
      have hl := (lower_ball hi hp (hu.2.trans hR')).trans
        (mul_le_mul_of_nonneg_left (measureReal_mono hm) (by norm_num))
      rw [density,← mul_div_assoc,le_div_iff₀ (by positivity)]
      exact (le_of_eq (by field_simp)).trans hl
    · exact setIntegral_mono_set (he.const_mul 8)
        (.of_forall fun _ => mul_nonneg (by norm_num)
          (div_nonneg measureReal_nonneg (by positivity))) (Filter.Eventually.of_forall (fun _ hx => hs hx))
  exact (mul_nonpos_of_nonneg_of_nonpos unitVolume_pos.le
    (Real.log_nonpos (div_nonneg hR.le (ha i).le) ((div_le_one (ha i)).mpr h.le))).trans
    (mul_nonneg (by norm_num) (nonneg ..))

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
