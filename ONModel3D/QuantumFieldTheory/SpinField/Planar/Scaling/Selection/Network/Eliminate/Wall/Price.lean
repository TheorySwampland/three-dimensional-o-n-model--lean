module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.First
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall

open Critical Stress.Fixed MeasureTheory
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped Ring RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {W : Submodule ℝ (space Q Δ)}
    {r : ℕ} {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℝ W)
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : κ → Test r} {G : κ → Outer} {A C : ℝ}

theorem column_price (F : κ → Test r) (x : W) :
    prediction (column e F x).val r ≤ ‖x‖ * ∑ i, prediction (F i).val r := by
  simp only [column_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.mul_sum]
  have h (i : κ) (_ : i ∈ Finset.univ) : IsBoundedObservable (⟪e i,x⟫ • (F i).val) :=
    IsBoundedObservable.smul (F i).property.1 _
  refine (Gap.Screen.Flow.prediction_sum h r).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [prediction_smul]
  have hi := abs_real_inner_le_norm (e i) x
  rw [e.orthonormal.1,one_mul] at hi
  exact mul_le_mul_of_nonneg_right hi (prediction_nonneg _ _)

variable [FiniteDimensional ℝ W]

theorem erase_price (hF : ∑ i, prediction (F i).val r ≤ A)
    (hi : ‖(channel e ν F G)⁻¹ʳ‖ ≤ 2)
    {X : Test r} (hx : prediction X.val r ≤ 1) (hg : ‖row e ν r G X‖ ≤ C) :
    prediction (erase e ν F G X).val r ≤ 1 + (2*C)*A := by
  let y := (channel e ν F G)⁻¹ʳ (row e ν r G X)
  have hy : ‖y‖ ≤ 2*C := ((channel e ν F G)⁻¹ʳ).le_of_opNorm_le_of_le hi hg
  have hv := (column_price e F y).trans
    (mul_le_mul hy hF (Finset.sum_nonneg fun i _ => prediction_nonneg _ _)
      ((norm_nonneg y).trans hy))
  have ht := prediction_add_le (X := X.val) X.property.1
    (IsBoundedObservable.smul (column e F y).property.1 (-1)) r
  rw [prediction_smul,abs_neg,abs_one,one_mul] at ht
  rw [erase_apply,Submodule.coe_sub,sub_eq_add_neg]
  rw [neg_one_smul] at ht
  exact ht.trans (add_le_add hx hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall
end
