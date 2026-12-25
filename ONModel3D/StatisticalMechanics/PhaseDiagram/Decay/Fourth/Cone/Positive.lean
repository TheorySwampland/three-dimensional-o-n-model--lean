module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone.Taylor

/-! The sign of the orthogonal deficit for one signed pair,
traceaxis/exchange.md, (1). The two nonnegative windows are read in the null
direction of one sign, the signed window is a real source of the other sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric rotate spinSymmetric_of_isotropic)
open Threshold (BoundaryState)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {f g h k : Site →₀ ℝ}

/-- The null direction of the opposite sign. -/
def null (i j : Fin N) (g : Site →₀ ℝ) : SpinConfiguration N → ℂ := line i j g (-g)

theorem line_scale (i j : Fin N) (f g : Site →₀ ℝ) (t : ℝ) (σ : SpinConfiguration N) :
    line i j (t • f) (t • g) σ = t * line i j f g σ := by
  rw [line,line,field_smul,field_smul]
  push_cast
  ring

theorem field_neg (i : Fin N) (g : Site →₀ ℝ) (σ : SpinConfiguration N) :
    field i (-g) σ = -field i g σ := by simp only [field_eq,map_neg]

section
variable (hs : IsSpinSymmetric ν) (hij : i ≠ j)
include hs hij

theorem null_line (g d : Site →₀ ℝ) :
    ∫ σ, (null i j g σ * line i j d d σ).re ∂ν.toMeasure = -(2 * green i ν g d) := by
  have he (σ : SpinConfiguration N) : (null i j g σ * line i j d d σ).re =
      (-(leg i g * leg i d) - leg j g * leg j d) σ := by
    simp only [null,line,field_neg,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      ContinuousMap.sub_apply,ContinuousMap.neg_apply,ContinuousMap.mul_apply,leg_apply]
    ring
  simp only [he]
  rw [← average_apply,map_sub,map_neg,two_eq hs hij,← green_average]
  ring

theorem null_pair (g h : Site →₀ ℝ) : ∫ σ, (null i j g σ * null i j h σ).re ∂ν.toMeasure = 0 := by
  have he (σ : SpinConfiguration N) : (null i j g σ * null i j h σ).re =
      (leg j g * leg j h - leg i g * leg i h) σ := by
    simp only [null,line,field_neg,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      ContinuousMap.sub_apply,ContinuousMap.mul_apply,leg_apply]
    ring
  simp only [he]
  rw [← average_apply,map_sub,two_eq hs hij,← green_average,sub_self]

theorem null_four (g h d : Site →₀ ℝ) :
    ∫ σ, (null i j g σ * null i j h σ * line i j d d σ^2).re ∂ν.toMeasure =
      8 * average ν (leg i d * leg i g * (leg j d * leg j h)) := by
  have he (σ : SpinConfiguration N) : (null i j g σ * null i j h σ * line i j d d σ^2).re =
      (leg j g * leg j h * (leg j d * leg j d) - leg i d * leg i d * (leg j g * leg j h) -
        leg i g * leg i h * (leg j d * leg j d) + leg i g * leg i h * (leg i d * leg i d) +
        (2:ℝ) • (leg i d * leg i g * (leg j d * leg j h)) +
        (2:ℝ) • (leg i d * leg i h * (leg j d * leg j g))) σ := by
    simp only [null,line,field_neg,pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,
      Complex.add_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
      Complex.ofReal_im,ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.mul_apply,
      ContinuousMap.smul_apply,smul_eq_mul,leg_apply]
    ring
  have hm : average ν (leg i g * leg i d * (leg j h * leg j d)) =
      average ν (leg i d * leg i g * (leg j d * leg j h)) := by
    rw [mul_comm (leg i g),mul_comm (leg j h)]
  simp only [he]
  rw [← average_apply]
  simp only [map_add,map_sub,map_smul,smul_eq_mul,four_other hs hij]
  rw [four_same hs hij g h d d,four_pair hs hij d h d g,four_pair hs hij d d g h,hm,
    mul_comm (leg i d) (leg i g),mul_comm (leg j d) (leg j h),hm]
  ring

end

theorem continuous_null (i j : Fin N) (g : Site →₀ ℝ) : Continuous (null i j g) :=
  continuous_line i j g (-g)

/-- The deficit of one signed window against two nonnegative windows. -/
theorem cross_nonneg (hs : BoundaryState β ν) (hij : i ≠ j) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (d : Site →₀ ℝ) : 0 ≤ cross i j ν d g d h := by
  have hi : IsSpinSymmetric ν := spinSymmetric_of_isotropic hs.isotropic
  have hd : Continuous (line i j d d) := continuous_line i j d d
  have hn {w : Site →₀ ℝ} (hw : 0 ≤ w) (x : Site) : |(-w) x| ≤ w x := by
    rw [Finsupp.neg_apply,abs_neg,abs_of_nonneg (hw x)]
  have hz (w : Site →₀ ℝ) : ∫ σ, (null i j w σ).re ∂ν.toMeasure = 0 :=
    odd_zero hi (Complex.continuous_re.comp (continuous_null i j w)) fun σ => by
      rw [null,line_neg,Complex.neg_re]
  have hr (t : ℝ) : source ν (fun σ => null i j g σ * null i j h σ) (line i j d d) t *
      source ν (fun _ => 1) (line i j d d) t ≤
        source ν (null i j h) (line i j d d) t * source ν (null i j g) (line i j d d) t := by
    have := line_rayleigh hs hij (hn hg) (hn hh) (t • d) (t • d)
    simpa only [source,null,line_scale,one_mul] using this
  have hT : Continuous fun σ => null i j g σ * null i j h σ :=
    (continuous_null i j g).mul (continuous_null i j h)
  have hT' : Continuous fun σ => (null i j g σ * null i j h σ * line i j d d σ).re :=
    Complex.continuous_re.comp (hT.mul hd)
  have h2 := source_two (ν := ν) hT hd (null_pair hi hij g h) (odd_zero hi hT' fun σ => by
    simp only [null,line_neg]
    rw [← Complex.neg_re]
    congr 1
    ring)
  have hq := le_of_tendsto_of_tendsto (h2.mul (source_zero (ν := ν) hd))
    ((source_one (ν := ν) (continuous_null i j h) hd (hz h)).mul
      (source_one (ν := ν) (continuous_null i j g) hd (hz g))) (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t^2 := pow_pos ht 2
    refine le_of_mul_le_mul_right ?_ hp
    refine (le_of_eq ?_).trans ((hr t).trans (le_of_eq ?_))
    · have : t ≠ 0 := ne_of_gt ht
      field_simp
    · have : t ≠ 0 := ne_of_gt ht
      field_simp)
  have h4 := null_four hi hij g h d
  rw [h4,null_line hi hij,null_line hi hij,green_comm h d,green_comm g d] at hq
  rw [cross_average]
  linarith

/-- The deficit is nonnegative for one signed window and two nonnegative ones. -/
theorem form_nonneg (hs : BoundaryState β ν) (hij : i ≠ j) (f : Site →₀ ℝ) (hh : 0 ≤ h)
    (hk : 0 ≤ k) : 0 ≤ form i j ν f f h k :=
  div_nonneg (add_nonneg (cross_nonneg hs hij hh hk f) (cross_nonneg hs hij hk hh f)) zero_le_two

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone
end
