module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slope.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Change the integration variable on each vertical line. The
translation depends only on the first coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slope

open Set Filter MeasureTheory Real
open Refined.Latitude (belt widths)
open Refined.Bow (pitch)
open Loop (patch Weight)
open scoped Topology

variable {f d : ℝ → ℝ} {η : ℝ × ℝ → ℝ}

def weight (η : ℝ × ℝ → ℝ) (d : ℝ → ℝ) (z : ℝ × ℝ) := η (z.1,z.2+d z.1)

def moved (η : ℝ × ℝ → ℝ) (f d : ℝ → ℝ) (z : ℝ × ℝ) := η z*f (z.2+d z.1)

def fixed (η : ℝ × ℝ → ℝ) (f d : ℝ → ℝ) (z : ℝ × ℝ) := weight η d z*f z.2

def major (K : ℝ) (f : ℝ → ℝ) (z : ℝ × ℝ) :=
  (belt.indicator (fun _ => K) z.1) * |f z.2|

theorem vanishes (hs : tsupport η ⊆ patch) {θ : ℝ} (ht : θ ∉ belt) (r : ℝ) :
    η (θ,r) = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => ht (hs h).1

namespace Local

variable (h : Local f)
include h

theorem major_integrable (K : ℝ) : Integrable (major K f) := by
  have hi : Integrable (belt.indicator fun _ => K) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const measure_Ioo_lt_top.ne)
  rw [Measure.volume_eq_prod]
  exact hi.mul_prod h.integrable.abs

theorem moving (hw : Weight η) (hd : Measurable d) : Integrable (moved η f d) := by
  obtain ⟨C,hC⟩ := h.bounded
  have ht : Integrable η := hw.smooth.continuous.integrable_of_hasCompactSupport hw.compact
  refine (ht.abs.mul_const C).mono' (hw.smooth.continuous.measurable.mul (h.measurable.comp
    (measurable_snd.add (hd.comp measurable_fst)))).aestronglyMeasurable ?_
  exact .of_forall fun z => by
    rw [moved,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)

theorem stationary (hw : Weight η) (hs : tsupport η ⊆ patch) (hd : Measurable d) :
    Integrable (fixed η f d) := by
  obtain ⟨K,_,hK⟩ := Latitude.test_bound hw
  have hm : Measurable (weight η d) := hw.smooth.continuous.measurable.comp
    (measurable_fst.prodMk (measurable_snd.add (hd.comp measurable_fst)))
  refine (h.major_integrable K).mono'
    (hm.mul (h.measurable.comp measurable_snd)).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [fixed,Real.norm_eq_abs,abs_mul,major]
  by_cases ht : z.1 ∈ belt
  · rw [indicator_of_mem ht]
    exact mul_le_mul_of_nonneg_right (hK _) (abs_nonneg _)
  rw [indicator_of_notMem ht,weight,vanishes hs ht,abs_zero]

theorem translate (hw : Weight η) (hs : tsupport η ⊆ patch) (hd : Measurable d) :
    (∫ z, moved η f d z) = ∫ z, fixed η f (-d) z := by
  rw [Measure.volume_eq_prod,integral_prod _ (h.moving hw hd),
    integral_prod _ (h.stationary hw hs hd.neg)]
  apply integral_congr_ae
  refine .of_forall fun θ => ?_
  dsimp only
  rw [← integral_add_right_eq_self (fun r => fixed η f (-d) (θ,r)) (d θ)]
  simp only [fixed,moved,weight,Pi.neg_apply,add_neg_cancel_right]

end Local
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slope
end
