module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Erase
import Mathlib.Tactic.Positivity

/-! Two pointwise bounds for a single magnetic subtraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Wall

open Finset MeasureTheory
open Critical Stress.Fixed Selection.Network
open Eliminate (low)
open Eliminate.Wall (Test Outer row channel column erase)
open scoped Ring

local notation "Ω" => SpinConfiguration 2

/-- The first size bound applies to every signed input and the second
one uses positivity of the original input. -/
structure Transfer (ν : ProbabilityMeasure Ω) (r s : ℕ) (ρ C D : ℝ)
    (E : Test r →ₗ[ℝ] Test s) : Prop where
  step : ∀ X, prediction (E X).val s ≤ ρ * prediction X.val r
  removed : ∀ (X : Test r) σ, |X.val σ - (E X).val σ| ≤ C * prediction X.val r
  positive : ∀ X : Test r, (∀ σ, 0 ≤ X.val σ) → ∀ σ,
    |X.val σ - (E X).val σ| ≤ D * ∫ τ, X.val τ ∂ν.toMeasure

variable {ν : ProbabilityMeasure Ω} {r s : ℕ}

def enlarge (h : r ≤ s) : Test r →ₗ[ℝ] Test s where
  toFun X := ⟨X.val,X.property.1,X.property.2.mono (coe_subset.mpr (Cut.box_subset h))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {Q : FieldLaw 2} {Δ q : ℝ} {κ : Type} [Fintype κ]
    (e : OrthonormalBasis κ ℝ (low Q Δ q)) {F : κ → Test r} {G : κ → Outer}
    {U V : ℝ}

theorem row_positive (hG : ∀ j σ, |(G j).val σ| ≤ V) (X : Test r) (hX : ∀ σ, 0 ≤ X.val σ) :
    ‖row e ν r G X‖ ≤ Fintype.card κ * V * ∫ σ, X.val σ ∂ν.toMeasure := by
  rw [Eliminate.Wall.row_apply]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (V * ∫ σ, X.val σ ∂ν.toMeasure)
    fun j _ => ?_).trans_eq ?_)
  · rw [norm_smul,e.orthonormal.1,mul_one,Real.norm_eq_abs,← integral_const_mul]
    refine abs_integral_le_integral_abs.trans
      (integral_mono ((G j).property.mul X.property.1 |>.integrable ν).abs
        ((X.property.1.integrable ν).const_mul V) fun σ => ?_)
    rw [abs_mul,abs_of_nonneg (hX σ)]
    exact mul_le_mul_of_nonneg_right (hG j σ) (hX σ)
  · rw [card_univ,nsmul_eq_mul,mul_assoc]

variable [FiniteDimensional ℝ (low Q Δ q)] {B : ℕ} {A C b : ℝ} {e}

theorem removed_bound (h : Height.Effective e ν A C b B r F G)
    (hU : 0 ≤ U) (hF : ∀ j σ, |(F j).val σ| ≤ U) (X : Test r) (σ : Ω) :
    |X.val σ - (erase e ν F G X).val σ| ≤ Fintype.card κ * U * 2 * ‖row e ν r G X‖ := by
  rw [Eliminate.Wall.erase_apply,Submodule.coe_sub,Pi.sub_apply,sub_sub_cancel]
  refine (Carrier.Spin.column_bound e hF _ _).trans ?_
  rw [mul_assoc (Fintype.card κ * U)]
  exact mul_le_mul_of_nonneg_left (((channel e ν F G)⁻¹ʳ).le_opNorm _ |>.trans
    (mul_le_mul_of_nonneg_right h.inverse (norm_nonneg _))) (by positivity)

theorem transfer (h : Height.Effective e ν A C b B r F G) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hF : ∀ j σ, |(F j).val σ| ≤ U) (hG : ∀ j σ, |(G j).val σ| ≤ V) :
    let K := Fintype.card κ * U * 2 * (2*C+1+Fintype.card κ*V)
    ∃ E, Transfer ν r (B*r) ((B:ℝ)^(-b)) K K E := by
  have hr : r ≤ B*r := Nat.le_mul_of_pos_left r hB
  refine ⟨(enlarge hr).comp (erase e ν F G), h.step, fun X σ => ?_, fun X hX σ => ?_⟩
  · refine (removed_bound h hU hF X σ).trans ?_
    rw [mul_assoc (Fintype.card κ * U * 2)]
    exact mul_le_mul_of_nonneg_left ((h.row_le X).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (prediction_nonneg _ _))) (by positivity)
  · refine (removed_bound h hU hF X σ).trans ?_
    rw [mul_assoc (Fintype.card κ * U * 2)]
    exact mul_le_mul_of_nonneg_left ((row_positive e hG X hX).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
        (integral_nonneg hX))) (by positivity)

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
