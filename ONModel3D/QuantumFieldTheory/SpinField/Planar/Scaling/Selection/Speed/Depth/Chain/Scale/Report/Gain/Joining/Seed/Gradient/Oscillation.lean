module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Gradient.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Reconstruct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two orientations of the positive part control the first moment of the centred remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Seed

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (positive project fiber Hilbert)
open Recovery.Letter (Word)
open Meet.Restart
open Reflect (windowField)
open Reflect.Trial (Admissible payment)
open Real (exp log)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {f : ∀ t, Word A t → ℝ} {i : Site}
    {L M m n R N r k C₀ L₀ : ℕ} {c d D K κ η : ℝ}

def centred (p : Letters A) (r : ℕ) (F : Word A R → ℝ) (x : Word A R) :=
  F x - border p (box R) (box r) F (shellWord r x)

theorem centre_eq (hp : ∀ V x, 0 < entries p V x)
    (r : ℕ) (F : Word A R → ℝ) (x : Word A R) :
    entries p (box R) x * centred p r F x = ∑ z, resample p r x z * (F x - F z) := by
  simp_rw [mul_sub]
  rw [sum_sub_distrib,← sum_mul,row hp,weighted,centred,mul_sub]

variable [Nonempty A]

def residue (p : Letters A) (f : ∀ t, Word A t → ℝ) (L n : ℕ) : Word A R → ℝ :=
  Carrier.remainder p (box R) (windowField f (3*L) n)

omit [Fintype A] [MeasurableSingletonClass A] in
theorem defect_eq (hp : ∀ V x, 0 < entries p V x) (f : ∀ t, Word A t → ℝ)
    (L n : ℕ) (x z : Word A R) :
    Trial.defect p f L n x z = residue p f L n z - residue p f L n x := by
  rw [Trial.defect,Real.log_div (hp _ _).ne' (hp _ _).ne']
  unfold residue Carrier.remainder
  ring

omit [Fintype A] [MeasurableSingletonClass A] in
theorem absolute (hp : ∀ V x, 0 < entries p V x) (f : ∀ t, Word A t → ℝ)
    (L n : ℕ) (x z : Word A R) :
    |residue p f L n x-residue p f L n z| =
      max 0 (Trial.defect p f L n x z) + max 0 (Trial.defect p f L n z x) := by
  rw [defect_eq hp,defect_eq hp]
  rcases le_total (residue p f L n x) (residue p f L n z) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h),
      max_eq_left (sub_nonpos.mpr h),add_zero,neg_sub]
  rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h),
    max_eq_right (sub_nonneg.mpr h),zero_add]

theorem oscillation (hp : ∀ V x, 0 < entries p V x) (hh : Homogeneous p)
    (hr : n+m ≤ R) (h : Trial.Strong p f L m r n R η) :
    ∑ x : Word A R, entries p (box R) x * |centred p r (residue p f L n) x| ≤ 2*η := by
  have ha := admissible hp hh hr r
  let G := fun x z : Word A R => max 0 (Trial.defect p f L n x z)
  have he : payment (resample p r) G ≤ η := (h 1 le_rfl _ ha).trans_eq (one_mul _)
  have he' : payment (resample p r) (fun x z => G z x) ≤ η := by
    refine le_trans ?_ he
    unfold payment
    rw [sum_comm]
    exact le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun z _ =>
      congrArg (· * G x z) (symmetric p r z x))
  rw [two_mul]
  refine le_trans ?_ (add_le_add he he')
  rw [← Reflect.Trial.payment_add,payment]
  refine sum_le_sum fun x _ => ?_
  rw [← abs_of_pos (hp (box R) x),← abs_mul,centre_eq hp]
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun z _ => ?_)
  rw [abs_mul,abs_of_nonneg (ha.nonneg _ _),absolute hp]

end Seed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
