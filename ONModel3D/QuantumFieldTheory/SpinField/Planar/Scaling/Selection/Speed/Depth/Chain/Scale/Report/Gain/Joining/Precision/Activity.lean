module

public import UniqueCFT.Lattice.Report.Law
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Fintype.Pi

/-! Split a finite letter activity into its sum and a part with
zero letter sum. Vacuum subtraction is applied to the first part,
so the second one remains available for the single-site correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset
open UniqueCFT.Report (Law)
open scoped Classical

abbrev Activity (A E : Type*) {I : Type*} (S : Finset I) := (↥S → A) → E

namespace Activity

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Law A) (d : A → E)

def size (d : A → E) := ∑ a, ‖d a‖

def residue (p : Law A) (d : A → E) (a : A) := d a - p.mass a • ∑ b, d b

def vacuum (d U : A → E) (c : ℝ) (a : A) := d a - c • U a

theorem split (U : A → E) (c : ℝ) (a : A) :
    vacuum d U c a = residue p d a + (p.mass a • ∑ b, d b) - c • U a := by
  rw [vacuum,residue,sub_add_cancel]

theorem sum_residue : ∑ a, residue p d a = 0 := by
  unfold residue
  rw [sum_sub_distrib,← sum_smul,p.total,one_smul,sub_self]

theorem sum_vacuum (U : A → E) (c : ℝ) :
    ∑ a, vacuum d U c a = (∑ a, d a) - c • ∑ a, U a := by
  unfold vacuum
  rw [sum_sub_distrib,smul_sum]

omit [NormedSpace ℝ E] in
theorem sum_le : ‖∑ a, d a‖ ≤ size d := norm_sum_le _ _

omit [NormedSpace ℝ E] in
theorem size_sub (f : A → E) : size (fun a => d a - f a) ≤ size d + size f := by
  unfold size
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => norm_sub_le _ _

theorem size_residue : size (residue p d) ≤ 2*size d := by
  refine (size_sub d (fun a => p.mass a • ∑ b, d b)).trans ?_
  rw [two_mul]
  refine add_le_add le_rfl ?_
  have he : size (fun a => p.mass a • ∑ b, d b) = ‖∑ b, d b‖ := by
    unfold size
    simp only [norm_smul,Real.norm_of_nonneg (p.positive _).le]
    rw [← sum_mul,p.total,one_mul]
  exact he.trans_le (sum_le d)

theorem size_vacuum (U : A → E) (c : ℝ) :
    size (vacuum d U c) ≤ size d + |c| * size U := by
  refine (size_sub d (fun a => c • U a)).trans_eq ?_
  simp only [size,norm_smul,Real.norm_eq_abs,mul_sum]

end Activity
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
