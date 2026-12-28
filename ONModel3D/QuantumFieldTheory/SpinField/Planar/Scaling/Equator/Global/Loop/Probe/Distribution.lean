module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Ratio.Latitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Shoulder
import Mathlib.Analysis.Real.Pi.Bounds

/-! Choose the radius law by projecting the very same latitude
weight used for the strong source. The whole angular patch lies
inside the interval of admissible two-shoulder experiments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe

open Filter MeasureTheory Set Real
open scoped Topology
open Ratio (radius)
open scoped ENNReal

variable {η : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {I : Set ℝ}

theorem radius_sides (hz : z ∈ patch) : radius z ∈ Icc (1:ℝ) 2 := by
  have hu := (Ratio.radius_mem hz).2.le
  obtain ⟨⟨h₁,h₂⟩,hy,hy'⟩ := hz
  have hx : |π/2-z.1| ≤ 1/50 := abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩
  have hs : 999/1000 < sin z.1 := by
    rw [← cos_pi_div_two_sub]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hsq
    linarith only [hsq,one_sub_sq_div_two_le_cos (x := π/2-z.1)]
  let u := π/6-z.2
  have hp : 1/300 < u := by unfold u; linarith only [hy',pi_gt_d2]
  have hp' : u ≤ 1/20 := by unfold u; linarith only [hy,pi_lt_d2]
  have hq : 0 < u := by linarith only [hp]
  have hv : 1/500 < sin u := by
    linarith only [sin_gt_sub_cube hq,hp,pow_le_pow_left₀ hq.le hp' 3]
  have hw : 1/2 ≤ cos (π/6) := by
    have h : π/6 ≤ 1 := by linarith only [pi_lt_d2]
    linarith only [one_sub_sq_div_two_le_cos (x := π/6),
      pow_le_pow_left₀ (by positivity : 0 ≤ π/6) h 2]
  have hm : sin z.2 ≤ 499/1000 := by
    have h := mul_le_mul hw hv.le (by norm_num) (by linarith only [hw])
    rw [show z.2 = π/6-u by unfold u; ring,sin_sub,sin_pi_div_six]
    linarith only [h,cos_le_one u]
  have hd : 0 < sin z.2 := sin_pos_of_pos_of_lt_pi (by linarith only [hy])
    (by linarith only [hy',pi_gt_three])
  refine ⟨?_,hu⟩
  rw [Ratio.radius,le_sub_iff_add_le,le_div_iff₀ hd]
  linarith only [hs,hm]

theorem radius_measurable : Measurable radius := by
  unfold radius
  fun_prop

def sheet (hw : Weight η) (hn : 0 ≤ η) : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨volume.withDensity (fun z => ENNReal.ofReal (η z)),by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hw.mass)
        (.of_forall fun z => hn z),hw.mass,ENNReal.ofReal_one]⟩

def distribution (hw : Weight η) (hn : 0 ≤ η) : ProbabilityMeasure ℝ :=
  (sheet hw hn).map radius

theorem supported (hw : Weight η) (hn : 0 ≤ η)
    (hi : MapsTo radius (tsupport η) I) (hm : MeasurableSet I) :
    ∀ᵐ v ∂(distribution hw hn).toMeasure, v ∈ I := by
  rw [distribution,ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff radius_measurable.aemeasurable hm).mpr
  apply (ae_withDensity_iff hw.smooth.continuous.measurable.ennreal_ofReal).mpr
  exact .of_forall fun z hz => hi (by
    by_contra h
    exact hz (by simp [image_eq_zero_of_notMem_tsupport h]))

def shoulder (hw : Weight η) (hn : 0 ≤ η) (hp : tsupport η ⊆ patch) :
    Potential.Shoulder where
  law := distribution hw hn
  support := supported hw hn (fun _ hz => radius_sides (hp hz)) measurableSet_Icc

theorem transfer (hw : Weight η) (hn : 0 ≤ η)
    {g : ℝ → ℝ} (hg : Integrable g (distribution hw hn).toMeasure) :
    (∫ x, g x ∂(distribution hw hn).toMeasure) = ∫ z, η z * g (radius z) := by
  rw [distribution,ProbabilityMeasure.toMeasure_map,
    integral_map radius_measurable.aemeasurable hg.aestronglyMeasurable]
  change (∫ z, g (radius z) ∂volume.withDensity (fun z => ENNReal.ofReal (η z))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hw.smooth.continuous.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe
end
