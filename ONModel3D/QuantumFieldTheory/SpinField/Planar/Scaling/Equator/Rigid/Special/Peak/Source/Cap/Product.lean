module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Moment
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Each local singularity is accompanied by a cost at the
opposite point or on a different pair. Full spherical integration
allows that pair to be integrated first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

theorem opposite_measurable : Measurable oppositeCost :=
  (measurable_const.sub (measurable_id.div_const _)).inv

theorem pole_measurable : Measurable poleCost :=
  (measurable_const.add opposite_measurable).add (measurable_id.div_const _).inv

theorem contact_measurable : Measurable contactCost :=
  measurable_id.pow_const (-(11 / 8) : ℝ)

theorem opposite_nonneg (p q : Point 2) : 0 ≤ oppositeCost (chord p q) := by
  rw [oppositeCost]
  exact inv_nonneg.mpr (by linarith only [(chord_mem p q).2])

theorem pole_nonneg (p q : Point 2) : 0 ≤ poleCost (chord p q) := by
  have h := opposite_nonneg p q
  have h' := (chord_mem p q).1
  unfold poleCost
  positivity

theorem contact_nonneg (p q : Point 2) : 0 ≤ contactCost (chord p q) :=
  Real.rpow_nonneg (chord_mem p q).1 _

theorem same_pair :
    Integrable (fun q => contactCost (chord 0 q) * (1 + oppositeCost (chord 0 q))) area := by
  have hm := measurable_pole 0
  refine ((contact_integrable.add opposite_integrable).const_mul 3).mono'
    (((contact_measurable.comp hm).mul
      (measurable_const.add (opposite_measurable.comp hm))).aestronglyMeasurable) ?_
  filter_upwards with q
  have hc := contact_nonneg 0 q
  have ho := opposite_nonneg 0 q
  simp only [Pi.add_apply, Real.norm_eq_abs, mul_add, mul_one]
  rw [abs_of_nonneg (add_nonneg hc (mul_nonneg hc ho))]
  by_cases hq : chord 0 q ≤ 1
  · have hd : 0 < 1 - chord 0 q / 4 := by linarith only [hq]
    have h₁ : oppositeCost (chord 0 q) ≤ 2 := by
      rw [oppositeCost, inv_le_iff_one_le_mul₀ hd]
      linarith only [hq]
    linarith only [mul_le_mul_of_nonneg_left h₁ hc, ho]
  · have h₁ : contactCost (chord 0 q) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge hq) (by norm_num)
    linarith only [mul_le_of_le_one_left ho h₁, ho, hc]

variable {f : ℝ → ℝ} {g : Point 2 → ℝ}

theorem integrable_row (hm : Measurable f)
    (hf : Integrable (fun q => f (chord 0 q)) area) (hg : Integrable g area) :
    Integrable (fun a : Point 2 × Point 2 => f (chord a.1 a.2) * g a.1)
      (area.prod area) := by
  have h₁ := (hm.comp measurable_chord).aestronglyMeasurable (μ := area.prod area)
  refine (integrable_prod_iff (f := fun a : Point 2 × Point 2 => f (chord a.1 a.2) * g a.1)
    (h₁.mul (hg.comp_fst area).aestronglyMeasurable)).mpr ?_
  refine ⟨Eventually.of_forall fun p => (integrable_centered hf p).mul_const (g p), ?_⟩
  refine (hg.norm.const_mul (∫ q, ‖f (chord 0 q)‖ ∂area)).congr ?_
  filter_upwards with p
  simp only [norm_mul, integral_mul_const, centered p (fun t => ‖f t‖)]

theorem integrable_column (hm : Measurable f)
    (hf : Integrable (fun q => f (chord 0 q)) area) (hg : Integrable g area) :
    Integrable (fun a : Point 2 × Point 2 => f (chord a.1 a.2) * g a.2)
      (area.prod area) := by
  refine (integrable_row hm hf hg).swap.congr ?_
  filter_upwards with a
  exact congrArg (· * g a.2) (congrArg f (chord_comm a.2 a.1))

theorem integrable_chord (hm : Measurable f) (hf : Integrable (fun q => f (chord 0 q)) area) :
    Integrable (fun a : Point 2 × Point 2 => f (chord a.1 a.2)) (area.prod area) := by
  simpa only [mul_one] using integrable_row hm hf (integrable_const (1 : ℝ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap
end
