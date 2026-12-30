module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Follow
import Mathlib.Tactic.NormNum

/-! Duality on the reported table gives exactly the first absolute
moment, without a loss depending on the number of words. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical RealInnerProductSpace

namespace Projection

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {W : Hilbert p} {a c C ε η d D : ℝ} {L R n : ℕ} {i : Site}

private noncomputable def direction (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

private theorem sign (t : ℝ) : direction t * t = |t| := by
  by_cases h : 0 ≤ t
  · rw [direction,ite_eq_left h,one_mul,abs_of_nonneg h]
  rw [direction,ite_eq_right h,neg_one_mul,abs_of_neg (lt_of_not_ge h)]

private theorem unit (t : ℝ) : |direction t| = 1 := by
  unfold direction
  split <;> simp

private theorem norm (p : Letters A) (f : Word A n → ℝ) (hf : ∀ x, |f x| = 1) :
    ‖(Hilbert.tests p).expand (box n) f‖ = 1 := by
  have he : ∀ x, f x * f x = 1 := fun x => by
    rw [← sq,← sq_abs,hf,one_pow]
  have h := Contact.expand_pair p (box n) f f
  simp only [real_inner_self_eq_norm_sq,he,mul_one,Meet.Reading.total] at h
  exact (sq_eq_one_iff.mp h).resolve_right (by
    intro hn
    exact (norm_nonneg _).not_gt (hn.trans_lt (by norm_num)))

/-- A signed test is fixed separately for each finite box. -/
theorem comparison (p : Letters A) {W : Hilbert p} (f g : Word A n → ℝ)
    (h : ∀ u : Word A n → ℝ, (∀ y, |u y| = 1) →
      |(∑ y, entries p (box n) y * (u y * f y)) -
        ⟪(Hilbert.tests p).expand (box n) u,W⟫| ≤ ε)
    (hw : ‖W - (Hilbert.tests p).expand (box n) g‖ ≤ η) :
    ∑ y, entries p (box n) y * |f y - g y| ≤ ε + η := by
  let u (y : Word A n) := direction (f y - g y)
  have hu : ∀ y, |u y| = 1 := fun _ => unit _
  let U := (Hilbert.tests p).expand (box n) u
  have he : ∑ y, entries p (box n) y * |f y - g y| =
      (∑ y, entries p (box n) y * (u y * f y)) -
        ⟪U,(Hilbert.tests p).expand (box n) g⟫ := by
    unfold U
    rw [Contact.expand_pair,← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_sub,← mul_sub,show u y * (f y - g y) = _ from sign _]
  rw [he,← sub_add_sub_cancel _ ⟪U,W⟫,← inner_sub_right]
  refine add_le_add ((le_abs_self _).trans (h u hu)) ?_
  have hx : ‖U‖ = 1 := norm p u hu
  exact (real_inner_le_norm _ _).trans (by rw [hx,one_mul]; exact hw)

end Projection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
