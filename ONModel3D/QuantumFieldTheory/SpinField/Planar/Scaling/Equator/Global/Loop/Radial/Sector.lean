module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Sector
public import UniqueCFT.Entropy.Loop.Force
import Mathlib.MeasureTheory.Integral.Prod

/-! The measured two-radius sector. The endpoint uses the physical
horizontal force and both disk remainders at the indicated radii. Its
angular mean only averages the opening, leaving both radii fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial

open Filter MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {M B : ℝ}

def endpoint (S : Finset Sweep.Site → ℝ) (u x y : ℝ) :=
  loopProfile S (Shoulder.force S) (x,y) u

def mean (S : Finset Sweep.Site → ℝ) (b x y : ℝ) :=
  (∫ u in Ioc 0 b, endpoint S u x y) / b

theorem measurable (hs : StripEntropy S M) :
    Measurable (fun z : (ℝ × ℝ) × ℝ => endpoint S z.2 z.1.1 z.1.2) := by
  have hm := (Shoulder.measurable_force S).comp (show Measurable
    (fun z : (ℝ × ℝ) × ℝ => ((exp z.1.1, exp z.1.2), z.2)) by fun_prop)
  simp only [Function.comp_def] at hm
  unfold endpoint loopProfile
  have hd := hs.continuous_disk.measurable
  exact (((hd.comp measurable_fst.fst).add (hd.comp measurable_fst.snd)).div measurable_const).add
    ((measurable_const.mul ((measurable_exp.comp measurable_fst.fst).add
      (measurable_exp.comp measurable_fst.snd))).mul hm)

theorem endpoint_measurable (hs : StripEntropy S M) (b : ℝ) :
    Measurable (Function.uncurry (endpoint S b)) :=
  by
    have h := (measurable hs).comp (show Measurable (fun z : ℝ × ℝ => (z,b)) by fun_prop)
    change Measurable (fun z : ℝ × ℝ => endpoint S b z.1 z.2)
    simpa only [Function.comp_def] using h

theorem mean_measurable (hs : StripEntropy S M) :
    Measurable (fun z : (ℝ × ℝ) × ℝ => mean S z.2 z.1.1 z.1.2) := by
  let A := {q : ((ℝ × ℝ) × ℝ) × ℝ | q.2 ∈ Ioc 0 q.1.2}
  let f (q : ((ℝ × ℝ) × ℝ) × ℝ) := endpoint S q.2 q.1.1.1 q.1.1.2
  have ha : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.snd)
  have hf : Measurable f := by
    have h := (measurable hs).comp (show Measurable
      (fun z : ((ℝ × ℝ) × ℝ) × ℝ => (z.1.1,z.2)) by fun_prop)
    simpa only [Function.comp_def,f] using h
  have he (z : (ℝ × ℝ) × ℝ) :
      mean S z.2 z.1.1 z.1.2 = (∫ u, A.indicator f (z,u)) / z.2 := by
    rw [mean,← integral_indicator measurableSet_Ioc]
    rfl
  simp_rw [he]
  have hi : Measurable (Function.uncurry (fun z u => A.indicator f (z,u))) := hf.indicator ha
  exact hi.stronglyMeasurable.integral_prod_right.measurable.div measurable_snd

theorem sector (hs : StripEntropy S M) (h : Shoulder.Balance S B) :
    Potential.Sector (mean S) (endpoint S) B := by
  have hm (x y : ℝ) : MonotoneOn (fun u => endpoint S u x y) (Ioc 0 B) :=
    fun _ ha _ hb hab => add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (h.mono hs.submod hs.site (exp_pos x) (exp_pos y) ha hb hab)
      (mul_pos pi_pos (add_pos (exp_pos x) (exp_pos y))).le)
  refine ⟨h.positive,hm,fun x y => ?_,fun b hb x y => ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h.positive.le]
    have hf : Measurable (fun u => endpoint S u x y) :=
      by
        have hh := (measurable hs).comp (show Measurable (fun u : ℝ => ((x,y),u)) by fun_prop)
        simpa only [Function.comp_def] using hh
    let D := (diskLog S x + diskLog S y) / 2
    refine Integrable.of_bound hf.aestronglyMeasurable
      (max |D| |endpoint S B x y|) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs,abs_le]
    have hl : D ≤ endpoint S u x y :=
      le_add_of_nonneg_right (mul_nonneg
        (mul_pos pi_pos (add_pos (exp_pos x) (exp_pos y))).le
        (Shoulder.nonneg hs.submod hs.site _ _ _))
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hl),
      (hm x y hu ⟨h.positive,le_rfl⟩ hu.2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  · rw [mean,mul_div_cancel₀ _ hb.1.ne',intervalIntegral.integral_of_le hb.1.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial
end
