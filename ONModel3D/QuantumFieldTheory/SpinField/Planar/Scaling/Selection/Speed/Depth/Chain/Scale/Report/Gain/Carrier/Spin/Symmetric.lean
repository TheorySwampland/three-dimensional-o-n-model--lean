module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Low
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.First
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite symmetry means and centering of spin functions. Their
pointwise bounds only use the size of the original function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory
open Critical Stress.Fixed Stress.Fixed.Construction
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {Γ : Type} [Group Γ] [Fintype Γ] {T : Γ → Ω → Ω} {ν : ProbabilityMeasure Ω} {X Y : Ω → ℝ}

/-- The mean over the group. -/
def mean (T : Γ → Ω → Ω) (X : Ω → ℝ) (σ : Ω) : ℝ := (Fintype.card Γ:ℝ)⁻¹*∑ a, X (T a σ)

def center (ν : ProbabilityMeasure Ω) (X : Ω → ℝ) (σ : Ω) : ℝ := X σ-∫ τ, X τ ∂ν.toMeasure

/-- Symmetric functions with mean zero. -/
def Balanced (T : Γ → Ω → Ω) (ν : ProbabilityMeasure Ω) : Set (Ω → ℝ) :=
  {X | (∀ a σ, X (T a σ) = X σ) ∧ ∫ σ, X σ ∂ν.toMeasure = 0}

theorem mean_bound {B : ℝ} (hB : ∀ σ, |X σ| ≤ B) (σ : Ω) : |mean T X σ| ≤ B := by
  have hc : (0:ℝ) < Fintype.card Γ := Nat.cast_pos.mpr Fintype.card_pos
  rw [mean,abs_mul,abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B fun a _ => hB _).trans_eq ?_)
  rw [nsmul_eq_mul,card_univ]

theorem mean_fixed (hX : ∀ a σ, X (T a σ) = X σ) : mean T X = X := by
  funext σ
  have hc : (Fintype.card Γ:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [mean,hX,sum_const,card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hc _

omit [Group Γ] in
theorem mean_sub (T : Γ → Ω → Ω) (X Y : Ω → ℝ) :
    mean T (fun σ => X σ-Y σ) = fun σ => mean T X σ-mean T Y σ := by
  funext σ
  simp only [mean,sum_sub_distrib,mul_sub]

theorem center_bounded (hX : IsBoundedObservable X) : IsBoundedObservable (center ν X) :=
  hX.sub (.of_continuous continuous_const)

theorem center_bound {B : ℝ} (hB : ∀ σ, |X σ| ≤ B) (σ : Ω) :
    |center ν X σ| ≤ 2*B := by
  have h : |∫ τ, X τ ∂ν.toMeasure| ≤ B := by
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono_of_nonneg (.of_forall fun τ => abs_nonneg _) (integrable_const B)
      (.of_forall hB)).trans_eq ?_
    rw [integral_const,probReal_univ,one_smul]
  exact (abs_sub _ _).trans ((add_le_add (hB σ) h).trans_eq (two_mul B).symm)

theorem center_fixed (hX : X ∈ Balanced T ν) : center ν (mean T X) = X := by
  funext σ
  rw [mean_fixed hX.1,center,hX.2,sub_zero]

theorem center_sub (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) :
    center ν (fun σ => X σ-Y σ) = fun σ => center ν X σ-center ν Y σ := by
  funext σ
  simp only [center]
  rw [integral_sub (hX.integrable _) (hY.integrable _)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
