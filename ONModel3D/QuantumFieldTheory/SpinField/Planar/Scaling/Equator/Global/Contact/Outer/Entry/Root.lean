module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Transfer.Square
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! An entry of a conditional amplitude Gram matrix involves two
nonnegative forecasts. The absolute value extends their geometric
mean to arbitrary representatives without changing these entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open MeasureTheory Filter Recovery.Separation.Transfer
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {p q : Ξ → ℝ} {P Q : ℕ → Ξ → ℝ}

def overlap (p q : Ξ → ℝ) (x : Ξ) := Real.sqrt |p x * q x|

omit [MeasurableSpace Ξ] in
theorem overlap_of_nonneg {x : Ξ} (hp : 0 ≤ p x) (hq : 0 ≤ q x) :
    overlap p q x = Real.sqrt (p x) * Real.sqrt (q x) := by
  rw [overlap, abs_of_nonneg (mul_nonneg hp hq), Real.sqrt_mul hp]

private theorem root_sq (a b : ℝ) : (Real.sqrt |a| - Real.sqrt |b|) ^ 2 ≤ |a-b| := by
  let x := Real.sqrt |a|
  let y := Real.sqrt |b|
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have h : |x-y| ≤ |x+y| := by
    rw [abs_of_nonneg (add_nonneg hx hy)]
    simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg hx, abs_of_nonneg hy] using abs_sub_le x 0 y
  calc
    _ = |x-y| * |x-y| := by rw [← sq, sq_abs]
    _ ≤ |x-y| * |x+y| := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = abs (|a| - |b|) := by
      rw [← abs_mul, mul_comm (x-y) (x+y), ← sq_sub_sq, show x ^ 2 = |a| from Real.sq_sqrt (abs_nonneg _),
        show y ^ 2 = |b| from Real.sq_sqrt (abs_nonneg _)]
    _ ≤ _ := abs_abs_sub_abs_le_abs_sub _ _

theorem mem_overlap (hp : MemLp p 2 ρ) (hq : MemLp q 2 ρ) : MemLp (overlap p q) 2 ρ := by
  have hi := (hp.integrable_mul hq).abs
  refine (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable)).mpr ?_
  exact hi.congr (.of_forall fun _ => (Real.sq_sqrt (abs_nonneg _)).symm)

theorem square_overlap (hp : Square ρ P p) (hq : Square ρ Q q) :
    Square ρ (fun n => overlap (P n) (Q n)) (overlap p q) := by
  have hf := mem_overlap hp.fixed hq.fixed
  have hv (n : ℕ) := mem_overlap (hp.varying n) (hq.varying n)
  refine ⟨hf,hv,squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun n => ?_) (hp.product hq).2⟩
  exact integral_mono (((hv n).sub hf).integrable_sq)
    (((hp.product hq).1 n).abs) fun _ => root_sq _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
