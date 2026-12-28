module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrate positive log likelihoods on arbitrary exceptional events.
The event can depend on the entire experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered

open MeasureTheory Finset White
open scoped Real

variable {ν : Channel.State} {X C H : ℝ} {f g : Sample → ℝ}

structure Estimate (ν : Channel.State) (X : ℝ) (f : Sample → ℝ) (C : ℝ) : Prop where
  finite : Integrable f (White.law ν X)
  event : ∀ E : Set Sample, (∫ p in E, max (f p) 0 ∂White.law ν X) ≤
    C * √((White.law ν X).real E)

private theorem tangent (x t : ℝ) (ht : 0 < t) :
    max x 0 ≤ t * Real.exp x + t⁻¹ := by
  have hk := sq_nonneg (t * Real.exp (x/2) - 1)
  have he : Real.exp (x/2)^2 = Real.exp x := by rw [sq, ← Real.exp_add, add_halves]
  rw [sub_sq, mul_pow, he] at hk
  refine max_le ?_ (by positivity)
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add, mul_inv_cancel₀ ht.ne']
  linarith only [hk, mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x/2)) ht.le, ht]

theorem Estimate.constant (ν : Channel.State) (X : ℝ) (hc : 0 ≤ C) :
    Estimate ν X (fun _ => C) C := by
  refine ⟨integrable_const _,fun E => ?_⟩
  simp only [max_eq_left hc, setIntegral_const, smul_eq_mul]
  rw [mul_comm C]
  apply mul_le_mul_of_nonneg_right _ hc
  have h : (White.law ν X).real E ≤ 1 := measureReal_le_one
  exact (Real.le_sqrt measureReal_nonneg measureReal_nonneg).mpr
    (by nlinarith only [h, (measureReal_nonneg (μ := White.law ν X) (s := E))])

theorem Estimate.unit (hf : Integrable f (White.law ν X))
    (he : (∫ p, Real.exp (f p) ∂White.law ν X) = 1) : Estimate ν X f 2 := by
  let μ := White.law ν X
  have hi : Integrable (fun p => Real.exp (f p)) μ := by
    by_contra hn
    exact zero_ne_one ((integral_undef hn).symm.trans he)
  refine ⟨hf,fun E => ?_⟩
  let t := √(μ.real E)
  rcases (measureReal_nonneg (μ := μ) (s := E)).eq_or_lt with h|h
  · have hz := (measureReal_eq_zero_iff (measure_ne_top μ E)).mp h.symm
    change (∫ p in E, max (f p) 0 ∂μ) ≤ 2 * √(μ.real E)
    simp [hz,measureReal_def]
  have ht : 0 < t := Real.sqrt_pos.mpr h
  have hm : μ.real E = t^2 := (Real.sq_sqrt h.le).symm
  have hp := (setIntegral_le_integral (s := E) hi
    (ae_of_all _ fun p => (Real.exp_pos (f p)).le)).trans_eq he
  calc
    _ ≤ ∫ p in E, t * Real.exp (f p) + t⁻¹ ∂μ :=
      integral_mono (hf.sup (integrable_const 0)).restrict
        ((hi.restrict.const_mul t).add (integrable_const _)) (fun p => tangent _ _ ht)
    _ = t * (∫ p in E, Real.exp (f p) ∂μ) + μ.real E * t⁻¹ := by
      rw [integral_add (hi.restrict.const_mul t) (integrable_const _),
        integral_const_mul, setIntegral_const, smul_eq_mul]
    _ ≤ t * 1 + t^2 * t⁻¹ := by
      rw [hm]
      exact add_le_add (mul_le_mul_of_nonneg_left hp ht.le) le_rfl
    _ = 2 * t := by field_simp; ring

theorem Estimate.add (hf : Estimate ν X f C) (hg : Estimate ν X g H) :
    Estimate ν X (fun p => f p + g p) (C+H) := by
  refine ⟨hf.finite.add hg.finite,fun E => ?_⟩
  have hi : Integrable (fun p => max (f p) 0) (White.law ν X) := hf.finite.sup (integrable_const 0)
  have hj : Integrable (fun p => max (g p) 0) (White.law ν X) := hg.finite.sup (integrable_const 0)
  rw [add_mul]
  refine le_trans ?_ (add_le_add (hf.event E) (hg.event E))
  rw [← integral_add hi.restrict hj.restrict]
  exact integral_mono (((hf.finite.add hg.finite).sup (integrable_const 0)).restrict)
    (hi.restrict.add hj.restrict) fun _ => max_le
      (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))

theorem Estimate.dominate (hg : Estimate ν X g C) (hf : Integrable f (White.law ν X))
    (he : ∀ p, f p ≤ g p) : Estimate ν X f C := by
  refine ⟨hf,fun E => le_trans ?_ (hg.event E)⟩
  exact integral_mono (hf.sup (integrable_const 0)).restrict
    (hg.finite.sup (integrable_const 0)).restrict fun p => max_le_max (he p) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered
end
