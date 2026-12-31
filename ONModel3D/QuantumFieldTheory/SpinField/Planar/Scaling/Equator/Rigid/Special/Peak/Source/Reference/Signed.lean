module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Differential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Differentiate the reference window instead of the lattice
word. For a signed window of integral zero the common contact
count cancels before any estimate of its size is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference

open Filter MeasureTheory Real Set
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile (bump bump_smooth bump_compact bump_support smooth)
open scoped Topology ContDiff

variable {j : ℝ → ℝ}

def signed (F : Frame) (j : ℝ → ℝ) (L h s : ℝ) :=
  ∫ v, j v * (F.count h - F.traceSum L h (F.tracePoint s v) / 2)

def mass (j : ℝ → ℝ) := ∫ v, |j v|

theorem mass_nonneg (j : ℝ → ℝ) : 0 ≤ mass j :=
  integral_nonneg fun _ => abs_nonneg _

variable {F : Frame} {L h s B D a : ℝ}

theorem Test.bound (hj : Test j) (hz : (∫ v, j v) = 0) (hs : |s| ≤ B)
    (_ha : 0 < a) (_hD : 0 < D)
    (ht : ∀ y, |y| ≤ B+1 → |traceAt F L h y| ≤ D * a) :
    |signed F j L h s| ≤ mass j * D * a := by
  let f v := j v * (F.traceSum L h (F.tracePoint s v) / 2)
  have hb (v) : ‖f v‖ ≤ |j v| * (D*a) := by
    unfold f
    rw [Real.norm_eq_abs, abs_mul]
    rcases le_or_gt |v| 1 with hv|hv
    · have hl := ht (s-v) ((abs_sub ..).trans (add_le_add hs hv))
      rw [traceAt_eq] at hl
      rw [abs_div, abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left ((div_le_self (abs_nonneg _) one_le_two).trans hl)
        (abs_nonneg _)
    simp [hj.support v hv]
  have hm : Measurable (fun v => F.traceSum L h (F.tracePoint s v)) :=
    (measurable_from_nat (f := fun w => F.traceSum L h (site w))).comp
      (Nat.measurable_ceil.comp (measurable_exp.comp (measurable_const.sub measurable_id)))
  have hi := hj.integrable.abs.mul_const (D*a)
  have hf : Integrable f := hi.mono'
    (hj.regular.continuous.measurable.mul (hm.div_const 2)).aestronglyMeasurable (.of_forall hb)
  have he : signed F j L h s = -(∫ v, f v) := by
    unfold signed
    simp only [mul_sub]
    rw [integral_sub (hj.integrable.mul_const _) hf, integral_mul_const, hz, zero_mul, zero_sub]
  rw [he, abs_neg, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hi (.of_forall hb)).trans_eq
    (by rw [integral_mul_const, mass, mul_assoc])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference
end
