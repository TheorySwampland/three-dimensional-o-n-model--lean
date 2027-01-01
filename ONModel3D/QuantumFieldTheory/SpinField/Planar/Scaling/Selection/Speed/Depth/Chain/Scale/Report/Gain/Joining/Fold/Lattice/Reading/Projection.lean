module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Definition
import Mathlib.Tactic.Ring

/-! The square of a finite projection is a pairing with the same bounded exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice

open Finset Reference
open Word.Survey (Sheet innerSheet)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Reference.Expansion ℕ A X} {s k m n j N : ℕ} {e : Site} {x : X}
    {S V : Finset Site}

open WordJet.Shield (twin twin_right kernel kernel_nonneg kernel_le_one)
variable [MeasurableSpace A] {q : Letters A} {f : (↥(box (2*N)) → A) → ℝ}

theorem predict_const {y z : Sheet N A} (h : curtain N y = curtain N z) :
    predict q N f y = predict q N f z := by
  have hk {U B : Type} [Fintype U] (q : U → ℝ) (b : U → B) (y z : U)
      (h : b y = b z) : kernel univ q b y = kernel univ q b z := by
    funext t
    simp only [kernel,WordJet.Shield.mass,h]
  rw [predict,hk _ _ y z h]
  rfl

theorem predict_far (y z : Sheet N A) (h : ∀ i : ↥(box (4*N)), ((N/2:ℕ):ℝ) ≤ ‖i.val‖ →
    y i = z i) : predict q N f y = predict q N f z := by
  apply predict_const
  funext i
  exact h i.val (le_of_not_ge (fun hi => i.property (Critical.mem_box_norm.mpr hi)))

theorem predict_le {b : ℝ} (hb : 0 ≤ b) (hf : ∀ y, |f y| ≤ b) (y : Sheet N A) :
    |predict q N f y| ≤ b := by
  have hq (t : Sheet N A) (_ : t ∈ univ) : 0 ≤ entries q (box (4*N)) t := MeasureTheory.measureReal_nonneg
  let K := kernel univ (entries q (box (4*N))) (curtain N) y
  refine (abs_sum_le_sum_abs ..).trans (le_trans (b :=
    ∑ z, K z * b) (sum_le_sum fun z hz => ?_) ?_)
  · rw [abs_mul,abs_of_nonneg (kernel_nonneg hq (curtain N) y hz)]
    exact mul_le_mul_of_nonneg_left (hf _) (kernel_nonneg hq (curtain N) y hz)
  rw [← sum_mul]
  exact mul_le_of_le_one_left hb (kernel_le_one ..)

theorem energy (q : Letters A) (N : ℕ) (f : (↥(box (2*N)) → A) → ℝ) :
    ∑ y, entries q (box (4*N)) y * |predict q N f y|^2 =
      ∑ y, entries q (box (4*N)) y * (f (innerSheet N y)*predict q N f y) := by
  have hq (t : Sheet N A) (_ : t ∈ univ) : 0 ≤ entries q (box (4*N)) t := MeasureTheory.measureReal_nonneg
  let K := kernel univ (entries q (box (4*N))) (curtain N)
  rw [← twin_right hq (curtain N) (fun y => f (innerSheet N y)*predict q N f y)]
  refine sum_congr rfl fun y _ => ?_
  rw [sq_abs,pow_two,show predict q N f y = ∑ z, K y z * f (innerSheet N z) from rfl,
    sum_mul,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  change entries q _ y * (K y z * _ * predict q N f y) =
    entries q _ y * K y z * (_ * predict q N f z)
  by_cases h : curtain N y = curtain N z
  · rw [predict_const h]
    ring
  simp only [K,kernel,ite_eq_right (Ne.symm h),mul_zero,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice
end
