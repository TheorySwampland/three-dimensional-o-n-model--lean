module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Continuity
import Mathlib.Tactic.Linarith

/-! # Read the inverse time test across a finite window -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

open Filter MeasureTheory
open scoped Topology
open UniqueCFT.Selection UniqueCFT.Selection.Loop Set

variable {α τ a b : ℝ} {f φ : ℝ → ℝ}

private theorem swap (hab : a ≤ b) (hf : Measurable f)
    (hc : ∃ g, Continuous g ∧ ∀ x : ℝ, |f x| ≤ g x)
    (hφ : Continuous φ) (τ : ℝ) :
    IntegrableOn (fun s => φ s * ∫ x in a..b, f (x+τ*s)) (Ioc (-1:ℝ) 1) ∧
    (∫ s in (-1:ℝ)..1, φ s * ∫ x in a..b, f (x+τ*s)) =
      ∫ x in a..b, ∫ s in (-1:ℝ)..1, φ s * f (x+τ*s) := by
  obtain ⟨g,hg,h⟩ := hc
  have hi : Integrable (fun z : ℝ × ℝ => φ z.1 * f (z.2 + τ*z.1))
      ((volume.restrict (Ioc (-1) 1)).prod (volume.restrict (Ioc a b))) := by
    let G := fun z : ℝ × ℝ => |φ z.1| * g (z.2 + τ*z.1)
    have hm : Continuous G := (hφ.comp continuous_fst).abs.mul
      (hg.comp (continuous_snd.add (continuous_const.mul continuous_fst)))
    have hj : IntegrableOn G (Ioc (-1:ℝ) 1 ×ˢ Ioc a b) (volume.prod volume) :=
      (hm.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [IntegrableOn,← Measure.prod_restrict] at hj
    refine hj.mono' ((hφ.measurable.comp measurable_fst).mul
      (hf.comp (measurable_snd.add (measurable_const.mul measurable_fst)))).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)
  simp only [intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  have he (s : ℝ) : (∫ x in Ioc a b, φ s * f (x+τ*s)) =
      φ s * ∫ x in Ioc a b, f (x+τ*s) := integral_const_mul ..
  refine ⟨hi.integral_prod_left.congr (.of_forall he),?_⟩
  simp_rw [← he]
  exact integral_integral_swap (f := fun s x => φ s * f (x+τ*s)) hi

theorem interval_test (ha : 0 < α) (hτ : 0 < τ) (hab : a ≤ b)
    (hf : Measurable f) (hc : ∃ g, Continuous g ∧ ∀ x : ℝ, |f x| ≤ g x)
    (hw : ∀ x, Weighted α f x) (hφ : TimeTest φ) :
    IntegrableOn (fun s => φ s * ∫ x in a..b, f (x+τ*s)) (Ioc (-1:ℝ) 1) ∧
    IntegrableOn (fun s => correctedTest (α*τ) φ s * ∫ x in a..b, smooth α f (x+τ*s))
      (Ioc (-1:ℝ) 1) ∧
    (∫ s in (-1:ℝ)..1, φ s * ∫ x in a..b, f (x+τ*s)) =
      ∫ s in (-1:ℝ)..1, correctedTest (α*τ) φ s * ∫ x in a..b, smooth α f (x+τ*s) := by
  have hh := continuous_smooth ha hf (hw 0)
  obtain ⟨hi,h₁⟩ := swap hab hf hc hφ.smooth.continuous τ
  obtain ⟨hj,h₂⟩ := swap hab hh.measurable ⟨_,hh.abs,fun _ => le_rfl⟩
    (hφ.continuous_corrected (α*τ)) τ
  refine ⟨hi,hj,h₁.trans (Eq.trans ?_ h₂.symm)⟩
  exact intervalIntegral.integral_congr fun x _ => scaled ha hτ hf (hw x) hφ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
end
