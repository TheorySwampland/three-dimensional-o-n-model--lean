module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Series
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Tactic.Positivity

/-! Ordered products of multilinear rows. The normalizing scalar
and the test row act on separate slots, and the product has
exactly the product norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient

open ContinuousMultilinearMap Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {i j n : ℕ}

def tensor (h : j+i = n) (a : E [×i]→L[ℝ] F) (b : E [×j]→L[ℝ] ℝ) :
    E [×n]→L[ℝ] F :=
  domDomCongrₗᵢ ℝ E F (finSumFinEquiv.trans (finCongr h))
    ((currySumEquiv ℝ (Fin j) (Fin i) E F).symm (b.smulRight a))

theorem tensor_apply (h : j+i = n) (a : E [×i]→L[ℝ] F) (b : E [×j]→L[ℝ] ℝ) (x : E) :
    tensor h a b (fun _ => x) = b (fun _ => x) • a (fun _ => x) := rfl

theorem tensor_norm (h : j+i = n) (a : E [×i]→L[ℝ] F) (b : E [×j]→L[ℝ] ℝ) :
    ‖tensor h a b‖ = ‖a‖ * ‖b‖ := by
  rw [tensor,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,norm_smulRight,mul_comm]

variable {Ω : Type} [Fintype Ω]

abbrev TestDual (Ω : Type) [Fintype Ω] := (Ω → ℝ) →L[ℝ] ℝ

def evaluation (x : Ω) : TestDual Ω := ContinuousLinearMap.proj x

theorem evaluation_norm (x : Ω) : ‖evaluation x‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  exact norm_le_pi_norm f x

def power (n : ℕ) (x : Ω) : (Ω → ℝ) [×n]→L[ℝ] ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap
    (fun _ => evaluation x)

theorem power_apply (n : ℕ) (x : Ω) (f : Ω → ℝ) :
    power n x (fun _ => f) = f x ^ n := by
  change (∏ _ : Fin n, f x) = _
  rw [prod_const,card_univ,Fintype.card_fin]

theorem power_norm (n : ℕ) (x : Ω) : ‖power n x‖ ≤ 1 := by
  refine (norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_mkPiAlgebra,one_mul]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => evaluation_norm x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient
