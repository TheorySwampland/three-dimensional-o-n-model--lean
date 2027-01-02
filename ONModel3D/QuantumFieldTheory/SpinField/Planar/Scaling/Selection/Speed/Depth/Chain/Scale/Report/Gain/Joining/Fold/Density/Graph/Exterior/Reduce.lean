module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Weight
import Mathlib.Tactic.Positivity

/-! A second, slightly stronger discount accommodates the variation of a measured kernel with the observation time. The represented history does not change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Network Resolve
open scoped Classical

variable {X E V U : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {C γ : ℝ}

variable {η : ℝ}

def multiplier (γ η : ℝ) (n : ℤ) : Both E →L[ℝ] E :=
  weight (γ/η) n • branch n

theorem multiplier_bound (hγ : γ ∈ Set.Ioo (0:ℝ) η) (n : ℤ) :
    ‖multiplier (E := E) γ η n‖ ≤ 1 := by
  have h := hγ.1.trans hγ.2
  have ht := div_pos hγ.1 h
  rw [multiplier,norm_smul,Real.norm_of_nonneg (weight_pos ht n).le]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ ht.le (div_le_one_of_le₀ hγ.2.le h.le))).trans (branch_norm n)

def reduce (γ η : ℝ) : Both E →L[ℝ] Both E :=
  if h : γ ∈ Set.Ioo (0:ℝ) η then
    array (multiplier γ η) zero_le_one (multiplier_bound h)
  else 0

theorem reduce_read (hγ : γ ∈ Set.Ioo (0:ℝ) η) (u : Both E) (n : ℤ) :
    branch n (reduce γ η u) = weight (γ/η) n • branch n u := by
  rw [reduce,dite_eq_left hγ,array_read]
  rfl

theorem reduce_matched (hγ : γ ∈ Set.Ioo (0:ℝ) η) (u : Both E) :
    matched (reduce γ η u) := by
  rw [reduce,dite_eq_left hγ]
  exact array_matched ..

theorem reduce_cost (hγ : γ ∈ Set.Ioo (0:ℝ) η) (u : Both E) (n : ℤ) :
    ‖branch n (reduce γ η u)‖ ≤ weight (γ/η) n * ‖u‖ := by
  have ht := weight_pos (div_pos hγ.1 (hγ.1.trans hγ.2)) n
  rw [reduce_read hγ,norm_smul,Real.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_left (branch_bound u n) ht.le

theorem weight_ratio (γ η : ℝ) (n : ℤ) :
    weight (γ/η) n = weight γ n * (weight η n)⁻¹ := by
  rw [weight,weight,weight,div_pow,div_eq_mul_inv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
