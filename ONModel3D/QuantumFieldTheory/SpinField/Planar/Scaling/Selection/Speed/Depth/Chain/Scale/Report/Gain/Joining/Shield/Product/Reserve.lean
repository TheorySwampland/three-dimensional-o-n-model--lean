module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Bottom
public import Mathlib.MeasureTheory.Measure.Tilted

/-! A finite tilt has a comparison constant independent of the later
restart. Choose the depth after the tilt and the number of shallow
tasks have both been fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

variable {T Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {w : Ω → ℝ} {a b q : ℝ}

theorem tilt_compare (ha : 0 < a) (hb : 0 < b)
    (hw : Measurable w) (h : ∀ x, w x ∈ Set.Icc a b)
    (f : Ω → ℝ) (hf : Bounded f) :
    (∫ x, f x ∂ν.tilted (fun x => Real.log (w x))) ≤ b/a * ∫ x, f x ∂ν := by
  have hp x := ha.trans_le (h x).1
  have hi : Integrable w ν :=
    (integrable_const b).mono' hw.aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (hp x).le]
      exact (h x).2)
  have hz : a ≤ ∫ x, w x ∂ν := by
    simpa using integral_mono (μ := ν) (integrable_const a) hi (fun x => (h x).1)
  rw [div_mul_eq_mul_div,← integral_const_mul,integral_tilted]
  simp only [Real.exp_log (hp _),smul_eq_mul,div_mul_eq_mul_div,integral_div]
  refine le_trans ?_ (div_le_div_of_nonneg_left
    (integral_nonneg fun x => mul_nonneg hb.le (hf.lower x)) ha hz)
  apply div_le_div_of_nonneg_right _ (ha.trans_le hz).le
  exact integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (hp x).le (hf.lower x))
    ((hf.integrable ν).const_mul b) (.of_forall fun x =>
      mul_le_mul_of_nonneg_right (h x).2 (hf.lower x))

theorem reserve_depth (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) (hu : q < 1)
    (M W V : ℕ) :
    ∃ N : ℕ, ∀ {T Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
      {w : Ω → ℝ} {L : Layout T}, L.pivot = M → L.width = W → N ≤ L.last →
      (∀ I : Finset T, (I.filter fun i => L.level i < L.pivot).card ≤ V) →
      Measurable w → (∀ x, w x ∈ Set.Icc a b) →
        Reserve L (ν.tilted fun x => Real.log (w x)) ν q (b/a) V := by
  obtain ⟨N,hN⟩ := enough_depth hq hu (div_pos hb ha) M W V
  refine ⟨N,?_⟩
  intro T Ω _ ν _ w L hp hw hn hf hm h
  subst M W
  exact ⟨hq,hu.le,(div_pos hb ha).le,tilt_compare ha hb hm h,hf,hN _ hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
