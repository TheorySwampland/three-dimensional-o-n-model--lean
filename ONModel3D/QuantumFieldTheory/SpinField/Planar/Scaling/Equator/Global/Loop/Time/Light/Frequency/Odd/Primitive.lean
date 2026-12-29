module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Even.Basic
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-! # The odd primitive and its one-sided real limit -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Filter Set Complex Metric
open scoped Topology

private theorem primitive : ∃ g : ℂ → ℂ, g 0 = 0 ∧ ∀ z, HasDerivAt g (peak z) z := by
  obtain ⟨g,h₀,hg⟩ := peak_entire.isExactOn_univ.with_val_at 0 0
  exact ⟨g,h₀,fun z => hg z (mem_univ z)⟩

def rise : ℂ → ℂ := primitive.choose

@[simp] theorem rise_zero : rise 0 = 0 := primitive.choose_spec.1

theorem rise_deriv (z : ℂ) : HasDerivAt rise (peak z) z := primitive.choose_spec.2 z

theorem rise_entire : Differentiable ℂ rise := fun z => (rise_deriv z).differentiableAt

theorem rise_neg (z : ℂ) : rise (-z) = -rise z := by
  have he (w : ℂ) : HasDerivAt (fun v => -rise (-v)) (peak w) w := by
    have hd := ((rise_deriv (-w)).comp w (hasDerivAt_id w).neg).neg
    change HasDerivAt (fun v : ℂ => -rise (-v)) _ w at hd
    simpa [peak_neg] using hd
  have h := isOpen_univ.eqOn_of_deriv_eq (g := fun w => -rise (-w)) isPreconnected_univ
    rise_entire.differentiableOn (fun w _ => (he w).differentiableAt.differentiableWithinAt)
    (fun w _ => (rise_deriv w).deriv.trans (he w).deriv.symm) (mem_univ (0 : ℂ)) (by simp)
  have hz := h (mem_univ z)
  change rise z = -rise (-z) at hz
  rw [hz,neg_neg]

private theorem real_deriv (x : ℝ) : HasDerivAt (fun t : ℝ => (rise (t : ℂ)).re) (peak (x : ℂ)).re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (rise_deriv (x : ℂ)).comp_ofReal

theorem rise_real (x : ℝ) : (rise (x : ℂ)).im = 0 := by
  have he (t : ℝ) : HasDerivAt (fun u : ℝ => (rise (u : ℂ)).im) 0 t := by
    simpa only [Function.comp_def,Complex.imCLM_apply,peak_real] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (rise_deriv (t : ℂ)).comp_ofReal
  simpa using is_const_of_deriv_eq_zero (fun t => (he t).differentiableAt) (fun t => (he t).deriv) x 0

private theorem rise_ofReal (x : ℝ) : ((rise (x : ℂ)).re : ℂ) = rise (x : ℂ) := by
  apply Complex.ext
  · simp
  · simpa only [Complex.ofReal_im] using (rise_real x).symm

private theorem real_mono : Monotone (fun x : ℝ => (rise (x : ℂ)).re) :=
  monotone_of_hasDerivAt_nonneg real_deriv peak_nonneg

private theorem real_bdd : BddAbove (range fun x : ℝ => (rise (x : ℂ)).re) := by
  have hd (t : ℝ) (ht : 1 ≤ t) :
      HasDerivAt (fun u : ℝ => -u⁻¹ - (rise (u : ℂ)).re) ((t^2)⁻¹ - (peak (t : ℂ)).re) t := by
    have h := ((hasDerivAt_id t).inv (zero_lt_one.trans_le ht).ne').neg.sub (real_deriv t)
    change HasDerivAt (fun u : ℝ => -u⁻¹ - (rise (u : ℂ)).re) _ t at h
    simpa only [id_eq,neg_div,neg_neg,one_div] using h
  have hm : MonotoneOn (fun t : ℝ => -t⁻¹ - (rise (t : ℂ)).re) (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : 1 ≤ t := interior_subset ht
    rw [(hd t ht').deriv]
    exact sub_nonneg.mpr ((Complex.re_le_norm _).trans (peak_tail t (zero_lt_one.trans_le ht')))
  refine ⟨(rise (1 : ℂ)).re+1,?_⟩
  rintro _ ⟨x,rfl⟩
  by_cases hx : x ≤ 1
  · exact (real_mono hx).trans (le_add_of_nonneg_right zero_le_one)
  · have hx' := le_of_lt (lt_of_not_ge hx)
    have hi := hm (show (1:ℝ) ∈ Ici 1 from le_rfl) (show x ∈ Ici 1 from hx') hx'
    simp only [inv_one,ofReal_one] at hi
    linarith only [hi,inv_nonneg.mpr (zero_le_one.trans hx')]

def mass : ℝ := sSup (range fun x : ℝ => (rise (x : ℂ)).re)

private theorem re_le_mass (x : ℝ) : (rise (x : ℂ)).re ≤ mass :=
  le_csSup real_bdd (mem_range_self x)

theorem mass_pos : 0 < mass := by
  let g (x : ℝ) := (peak (x : ℂ)).re
  have ho : IsOpen {x : ℝ | 0 < g x} := isOpen_lt continuous_const
    (continuous_re.comp (peak_entire.continuous.comp continuous_ofReal))
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp ho 0 (by simp [g,peak_zero])
  have hm : StrictMonoOn (fun x : ℝ => (rise (x : ℂ)).re) (Icc 0 (ε/2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ => (real_deriv x).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [(real_deriv x).deriv]
    apply hsub
    have hx' : x ∈ Icc 0 (ε/2) := interior_subset hx
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hx'.1]
    exact hx'.2.trans_lt (half_lt_self hε)
  have h := hm (left_mem_Icc.mpr (half_pos hε).le) (right_mem_Icc.mpr (half_pos hε).le) (half_pos hε)
  exact (show 0 < (rise ((ε/2 : ℝ) : ℂ)).re by simpa using h).trans_le (re_le_mass _)

theorem rise_limit : Tendsto (fun x : ℝ => rise (x : ℂ)) atTop (𝓝 (mass : ℂ)) := by
  have h : Tendsto (fun x : ℝ => (rise (x : ℂ)).re) atTop (𝓝 mass) :=
    tendsto_atTop_isLUB real_mono (isLUB_csSup (range_nonempty _) real_bdd)
  exact ((continuous_ofReal.tendsto mass).comp h).congr rise_ofReal

theorem rise_real_bound (x : ℝ) : ‖rise (x : ℂ)‖ ≤ mass := by
  rw [← rise_ofReal x,Complex.norm_real,Real.norm_eq_abs]
  have h := re_le_mass (-x)
  rw [ofReal_neg,rise_neg,neg_re] at h
  exact abs_le.mpr ⟨neg_le.mp h,re_le_mass x⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
