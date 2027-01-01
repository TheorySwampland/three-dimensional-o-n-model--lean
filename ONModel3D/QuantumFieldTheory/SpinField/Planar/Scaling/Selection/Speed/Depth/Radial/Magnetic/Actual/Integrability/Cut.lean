module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Allowed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Normalize a bounded local test using its first moment and
the prescribed cut. The resulting test is admissible uniformly
in the cut and the support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Filter Finset Reference
open Meet.Reading (project total)
open Meet.Reading.Orbit renaming weight → stageWeight
open Word.Density (weight_nonneg Estimate)
open Reverse (normAt normAt_nonneg)
open Window (coefficient)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {N t b n k : ℕ} {q : Letters A} {S : Finset Site} {f : Reverse.Test A N}

theorem norm_one (hq : ∀ S x, 0 < entries q S x) (f : Reverse.Test A N) :
    normAt q 1 f = ∑ x, entries q (box N) x * |f x| := by
  have h := Reverse.normAt_power hq (show 0 < 1 from one_pos) f
  simp only [pow_one] at h
  exact h

theorem restrict_one (hq : ∀ S x, 0 < entries q S x) (h : S ⊆ box N) (g : (↥S → A) → ℝ) :
    normAt q 1 (g ∘ project h) = ∑ x, entries q S x * |g x| := by
  rw [norm_one hq,← sum_fiberwise _ (project h)]
  refine sum_congr rfl fun x _ => ?_
  have he : ∑ y with project h y = x, entries q (box N) y = entries q S x :=
    Meet.Reading.fiber q.toMeasure h x
  rw [← he,sum_mul]
  exact sum_congr rfl fun y hy => by rw [Function.comp_apply,(mem_filter.mp hy).2]

def divisor (q : Letters A) (t b n : ℕ) (f : Reverse.Test A N) :=
  1 + stageWeight (t+b) n * normAt q 1 f

theorem divisor_ge (q : Letters A) (t b n : ℕ) (f : Reverse.Test A N) :
    1 ≤ divisor q t b n f :=
  le_add_of_nonneg_right (mul_nonneg (weight_nonneg ..) (normAt_nonneg ..))

theorem allowed_cut (hq : ∀ S x, 0 < entries q S x) (hf : ∀ x, |f x| ≤ 1) (t b n : ℕ) :
    Allowed q t b ((stageWeight t n / divisor q t b n f) • f) := by
  have hw := weight_nonneg t n
  have hd := divisor_ge q t b n f
  have hp : 0 < divisor q t b n f := zero_lt_one.trans_le hd
  have he := div_nonneg hw hp.le
  refine ⟨((n:ℝ)+1)⁻¹,⟨by positivity,inv_le_one_of_one_le₀
    (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩,fun x => ?_,?_⟩
  · rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg he,inv_pow,inv_inv]
    exact (mul_le_of_le_one_right he (hf x)).trans (div_le_self hw hd)
  have hs : normAt q 1 ((stageWeight t n / divisor q t b n f) • f) =
      stageWeight t n / divisor q t b n f * normAt q 1 f := by
    rw [norm_one hq,norm_one hq,mul_sum]
    exact sum_congr rfl fun x _ => by
      rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg he,mul_left_comm]
  rw [hs,inv_pow,inv_pow,inv_inv,div_eq_mul_inv,mul_assoc,mul_comm _ (((n:ℝ)+1)^t)]
  refine mul_le_mul_of_nonneg_left ?_ hw
  rw [← div_eq_inv_mul,div_le_iff₀ hp,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  rw [mul_comm]
  exact le_add_of_nonneg_left zero_le_one

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
