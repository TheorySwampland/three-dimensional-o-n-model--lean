module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Time
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-! Move the common time translation from the sector table to the
compact test. The unknown readings need only be measurable in time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

variable {Ω : Type*} [MeasurableSpace Ω] {M : ℝ → ℝ → ℝ → ℝ} {B R p z : ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {x y : Ω → ℝ} {φ : ℝ → ℝ}

namespace Label

private theorem fixed (h : Label M B μ x y R) (J : ℝ → ℝ → ℝ)
    (hm : Measurable (Function.uncurry J)) :
    Measurable (fun t => ∫ r, J (t + x r) (t + y r) ∂μ) := by
  have hh : Measurable (fun w : ℝ × Ω => J (w.1 + x w.2) (w.1 + y w.2)) :=
    hm.comp (show Measurable (fun w : ℝ × Ω => (w.1 + x w.2, w.1 + y w.2)) from
      (measurable_fst.add (h.left.comp measurable_snd)).prodMk
        (measurable_fst.add (h.right.comp measurable_snd)))
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_table (h : Label M B μ x y R) (hp : 0 < p) (z : ℝ) :
    Measurable (fun t => table M p μ x y (t, z)) := by
  let _ := probability hp
  exact h.fixed _ (measurable_mixture (ρ := law p) h.meas (Real.exp z))

theorem measurable_price (h : Label M B μ x y R) (hp : 0 < p) (z : ℝ) :
    Measurable (fun t => price M p μ x y t z) := by
  have hraw := h.fixed (M (Real.exp z))
    (h.meas.comp (show Measurable (fun w : ℝ × ℝ => (w, Real.exp z)) from
      measurable_id.prodMk measurable_const))
  exact (hraw.sub (h.measurable_table hp z)).const_mul _

theorem convolution (h : Label M B μ x y R) (hf : Time φ) (hp : 0 < p)
    (hz : Real.exp z ≤ B) (t : ℝ) :
    table M p (μ.prod (distribution φ)) (shift x) (shift y) (t, z) =
      ∫ u, φ (u - t) * table M p μ x y (u, z) := by
  let _ := hf.probability
  let _ := probability hp
  obtain ⟨L, _, hL⟩ := hf.support
  have h' : Label M B (μ.prod (distribution φ)) (shift x) (shift y) (L+R) :=
    ⟨shift_measurable h.left, shift_measurable h.right, shift_support h.support hL,
      h.meas, h.bound⟩
  have hi : Integrable (fun w => mixture M (law p) (Real.exp z)
      (t + shift x w) (t + shift y w)) (μ.prod (distribution φ)) :=
    (h'.joint hp ⟨Real.exp_pos _, hz⟩ t).integral_prod_left
  rw [table, raw, integral_prod_symm _ hi, hf.integral]
  conv_rhs => rw [← integral_add_left_eq_self _ t]
  simp only [shift, table, raw, add_sub_cancel_left, add_assoc]

end Label

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
