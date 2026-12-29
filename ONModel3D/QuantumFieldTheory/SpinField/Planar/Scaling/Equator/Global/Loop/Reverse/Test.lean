module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Test.Shift
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A translated arm average pays at most the maximal test displacement
multiplied by its width and the local mass in the enlarged window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Filter MeasureTheory Set Real
open scoped Topology
open Potential (band)
open Potential.Radial (test test_smooth test_range)

variable {a : ℕ} {l c : ℝ} {f : ℝ → ℝ}

private theorem offset_bound (hc : |c|+l ≤ 1) {z : ℝ} (hz : z ∈ Ioo 0 l) :
    |c+z| ≤ |c|+l ∧ |c+z| ≤ 1 := by
  have h := (abs_add_le c z).trans (add_le_add le_rfl
    ((abs_of_pos hz.1).le.trans hz.2.le))
  exact ⟨h,h.trans hc⟩

private theorem joint (hc : |c|+l ≤ 1) (hm : Measurable f)
    (hi : IntegrableOn f (band (a+2))) :
    Integrable (fun p : ℝ × ℝ => f (p.1+c+p.2))
      ((volume.restrict (band (a+1))).prod (volume.restrict (Ioo 0 l))) := by
  have hh : Measurable (fun p : ℝ × ℝ => f (p.1+c+p.2)) :=
    hm.comp ((measurable_fst.add measurable_const).add measurable_snd)
  have hglob := hh.stronglyMeasurable
  refine (integrable_prod_iff' hglob.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    simp only [add_assoc]
    exact (translate_mass (offset_bound hc hz).2 hi).1
  refine Integrable.of_bound (hglob.norm.integral_prod_left).aestronglyMeasurable
    (∫ s in band (a+2), |f s|) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [Real.norm_eq_abs,add_assoc]
  exact (translate_mass (offset_bound hc hz).2 hi).2

private theorem drift_eq (hc : |c|+l ≤ 1) (hm : Measurable f)
    (hi : IntegrableOn f (band (a+2))) :
    IntegrableOn (drift f c l) (band (a+1)) ∧
    IntegrableOn (fun z => pair a (fun s => f (s+(c+z)))) (Ioo 0 l) ∧
    pair a (drift f c l) = ∫ z in Ioo 0 l, pair a (fun s => f (s+(c+z))) := by
  have h := joint hc hm hi
  let u := fun s z => test a s * f (s+c+z)
  have hg : Integrable (Function.uncurry u)
      ((volume.restrict (band (a+1))).prod (volume.restrict (Ioo 0 l))) := by
    refine h.bdd_mul (((test_smooth a).continuous.comp continuous_fst).aestronglyMeasurable)
      (c := 1) (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (test_range a p.1).1]
    exact (test_range a p.1).2
  have he (z : ℝ) : pair a (fun s => f (s+(c+z))) = ∫ s in band (a+1), u s z := by
    simp only [pair,u,add_assoc]
  refine ⟨h.integral_prod_left,?_,?_⟩
  · simp only [he]
    exact hg.integral_prod_right
  simp only [he]
  rw [← integral_integral_swap (f := u) hg]
  simp only [u,pair,drift,integral_const_mul]

theorem drift_bound (a : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → ℝ) (c l : ℝ),
    0 < l → |c|+l ≤ 1 → Measurable f → IntegrableOn f (band (a+2)) →
      IntegrableOn (drift f c l) (band (a+1)) ∧
      |pair a (drift f c l) - l*pair a f| ≤ C*l*(|c|+l)*(∫ s in band (a+2), |f s|) := by
  obtain ⟨C,hC,h⟩ := shift a
  refine ⟨C,hC,?_⟩
  intro f c l hl hc hm hi
  obtain ⟨hd,hj,he⟩ := drift_eq hc hm hi
  refine ⟨hd,?_⟩
  have hm₀ : 0 ≤ ∫ s in band (a+2), |f s| := integral_nonneg fun _ => abs_nonneg _
  have ht : (∫ _ in Ioo 0 l, pair a f) = l*pair a f := by
    rw [setIntegral_const,smul_eq_mul,volume_real_Ioo,sub_zero,max_eq_left hl.le]
  rw [he,← ht,← integral_sub hj (integrableOn_const measure_Ioo_lt_top.ne),← Real.norm_eq_abs]
  have hu := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun z => pair a (fun s => f (s+(c+z))) - pair a f)
    (C := C * (|c|+l) * (∫ s in band (a+2), |f s|))
    (s := Ioo 0 l) measure_Ioo_lt_top (by
      intro z hz
      rw [Real.norm_eq_abs]
      exact (h f _ (offset_bound hc hz).2 hi).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (offset_bound hc hz).1 hC) hm₀))
  rw [volume_real_Ioo,sub_zero,max_eq_left hl.le] at hu
  exact hu.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
