module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Period
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt

/-! Truncation on an exact symmetric interval, using one geometric factor to pay for the discarded periods and retaining one to sum the whole axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve

open Filter Finset
open scoped Topology

variable {l : Filter ℕ} {w : ℕ → ℝ}
    {E : Type*} [NormedAddCommGroup E] {f : ℤ → E} {a : E} {ρ D : ℝ}

def mass (ρ : ℝ) : ℝ := ∑' j : ℤ, (Real.sqrt ρ)^j.natAbs

theorem mass_nonneg (ρ : ℝ) : 0 ≤ mass ρ :=
  tsum_nonneg fun _ => by positivity

theorem signed_bound (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hD : 0 ≤ D)
    (hs : HasSum f a) (hf : ∀ j, ‖f j‖ ≤ D * ρ^j.natAbs) (m : ℕ) :
    ‖a - ∑ j ∈ Icc (-(m:ℤ)) (m:ℤ), f j‖ ≤ D * (Real.sqrt ρ)^m * mass ρ := by
  let B := Icc (-(m:ℤ)) (m:ℤ)
  let g : ℤ → E := fun j => if j ∈ B then f j else 0
  have hg : HasSum g (∑ j ∈ B, f j) := by
    have he (j) (hj : j ∉ B) : g j = 0 := ite_eq_right hj
    have ht : HasSum g (∑ j ∈ B, g j) := hasSum_sum_of_ne_finset_zero he
    rwa [sum_congr rfl (show ∀ j ∈ B, g j = f j from fun _ hj => ite_eq_left hj)] at ht
  have ht : Real.sqrt ρ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hρ.2)
  have hu : Summable (fun j : ℤ => (Real.sqrt ρ)^j.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa using summable_geometric_of_lt_one (Real.sqrt_nonneg ρ) ht
  refine (hs.sub hg).norm_le_of_bounded (hu.hasSum.mul_left (D * (Real.sqrt ρ)^m)) fun j => ?_
  change ‖f j - g j‖ ≤ _
  by_cases hj : j ∈ B
  · rw [show g j = f j from ite_eq_left hj,sub_self,norm_zero]
    positivity
  rw [show g j = 0 from ite_eq_right hj,sub_zero,mul_assoc]
  have hm : m ≤ j.natAbs := by
    simp only [B,mem_Icc] at hj
    omega
  refine (hf j).trans (mul_le_mul_of_nonneg_left ?_ hD)
  have he : ρ^j.natAbs = (Real.sqrt ρ)^j.natAbs * (Real.sqrt ρ)^j.natAbs := by
    rw [← mul_pow,Real.mul_self_sqrt hρ.1.le]
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (Real.sqrt_nonneg ρ) ht.le hm) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve
end
