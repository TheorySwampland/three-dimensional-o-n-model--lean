module

public import UniqueCFT.Selection.Loop.Shift
public import UniqueCFT.Selection.PotentialSmoothing
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-! # Rescale a unit time test around an arbitrary reading -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

open Real MeasureTheory Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop

variable {α τ x : ℝ} {f φ : ℝ → ℝ}

private theorem density (hτ : 0 < τ) (α x s z : ℝ) (f : ℝ → ℝ) :
    timeKernel (α*τ) (s-z) * f (x+τ*z) =
      τ * (timeKernel α (x+τ*s - (x+τ*z)) * f (x+τ*z)) := by
  rw [timeKernel,timeKernel,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hτ,
    show -(α*τ)*|s-z| = -α*(τ*|s-z|) by ring]
  ring

private theorem rescale (hτ : 0 < τ) (α x s : ℝ) (f : ℝ → ℝ) :
    timeAverage (α*τ) volume id (fun z => f (x+τ*z)) s = smooth α f (x+τ*s) := by
  rw [smooth_eq,timeAverage,timeAverage,← integral_add_left_eq_self
    (fun y => timeKernel α (x+τ*s-id y)*f y) x]
  simp only [id_eq,density hτ]
  rw [integral_const_mul,Measure.integral_comp_mul_left
    (fun v => timeKernel α (x+τ*s-(x+v))*f (x+v)),smul_eq_mul,
    abs_of_pos (inv_pos.mpr hτ),mul_inv_cancel_left₀ hτ.ne']

theorem scaled (ha : 0 < α) (hτ : 0 < τ) (hf : Measurable f)
    (hw : Weighted α f x) (hφ : TimeTest φ) :
    (∫ s in (-1:ℝ)..1, φ s * f (x+τ*s)) =
      ∫ s in (-1:ℝ)..1, correctedTest (α*τ) φ s * smooth α f (x+τ*s) := by
  have hi : Integrable (fun z => timeKernel (α*τ) (id z) * f (x+τ*z)) := by
    have he := ((integrable_comp_mul_left_iff _ hτ.ne').mpr hw).const_mul τ
    refine he.congr (.of_forall fun z => ?_)
    simpa only [id_eq,mul_zero,sub_zero,add_sub_add_left_eq_sub,zero_sub,abs_neg,timeKernel] using
      (density hτ α x 0 z f).symm
  have hm : Measurable (fun z => f (x+τ*z)) :=
    hf.comp (measurable_const.add (measurable_const.mul measurable_id))
  have hv := hφ.unsmooth (mul_pos ha hτ) measurable_id hm hi
  simp only [id_eq,rescale hτ] at hv
  rw [hv,intervalIntegral.integral_of_le (by norm_num)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hl : 1 ≤ |z| := by
    by_contra! h
    exact hz ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
  rw [(hφ.zero _ hl).1,zero_mul]

theorem correction (_ha : 0 < α) (hφ : TimeTest φ) :
    ∃ C > (0:ℝ), ∀ τ ∈ Ioc (0:ℝ) 1, ∀ s ∈ Icc (-1:ℝ) 1,
      |correctedTest (α*τ) φ s| ≤ C / τ^2 := by
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hφ.smooth.continuous.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hφ.continuous_corrected α).continuousOn
  refine ⟨1+|A|+|B|,by positivity,?_⟩
  rintro τ ⟨ht,hu⟩ s hs
  have hx := (hA s hs).trans (le_abs_self A)
  have hy := (hB s hs).trans (le_abs_self B)
  rw [Real.norm_eq_abs] at hx hy
  have he : correctedTest (α*τ) φ s * τ^2 =
      correctedTest α φ s - (1-τ^2)*φ s := by
    rw [correctedTest,correctedTest,mul_pow,div_mul_eq_div_div,sub_mul,div_mul_cancel₀ _ (by positivity)]
    ring
  rw [le_div_iff₀ (by positivity),← abs_of_nonneg (sq_nonneg τ),← abs_mul,he]
  have h₁ : τ^2 ≤ 1 := by nlinarith
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h₁)]
  linarith only [hy,hx,mul_nonneg (sq_nonneg τ) (abs_nonneg (φ s))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
end
