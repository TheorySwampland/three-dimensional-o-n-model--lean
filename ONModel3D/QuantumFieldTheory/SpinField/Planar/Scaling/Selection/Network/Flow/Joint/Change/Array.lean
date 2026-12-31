module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Panel

/-! Rectangular sampled columns and the powers acting on their
right. Both changes of dimension retain the actual finite bases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Letter.Period Letter.Period.Magnetic.Germ
open Slot.Grid (vector block sample_block)
open scoped Classical Matrix

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype τ]
    (D : ι → MvPowerSeries ι ℝ) (M : ℕ)
    {A : (ι → ℝ) → (κ → ℝ) →L[ℝ] τ → ℝ} {x : (ι → ℝ) → κ → ℝ}

local notation "J" => Separated.Quotient D M

def array (A : (ι → ℝ) → (κ → ℝ) →L[ℝ] τ → ℝ) : Matrix τ κ J :=
  Matrix.of fun i j => sample D M (fun z => A z (Pi.single j 1) i)

def realArray (L : (κ → ℝ) →L[ℝ] τ → ℝ) : Matrix τ κ J :=
  array D M (fun _ => L)

theorem realArray_entry (L : (κ → ℝ) →L[ℝ] τ → ℝ) (i : τ) (j : κ) :
    realArray D M L i j = entry i j L • (1 : Separated.Quotient D M) :=
  sample_const D M (entry i j L)

theorem array_apply (hA : AnalyticAt ℝ A 0) (hx : AnalyticAt ℝ x 0) :
    vector D M (fun z => A z (x z)) = array D M A *ᵥ vector D M x :=
  sample_block D M hA hx

theorem real_apply (L : (κ → ℝ) →L[ℝ] τ → ℝ) (hx : AnalyticAt ℝ x 0) :
    vector D M (fun z => L (x z)) = realArray D M L *ᵥ vector D M x :=
  array_apply D M (A := fun _ => L) analyticAt_const hx

omit [Fintype κ] in
theorem sampled_single (j : κ) :
    vector D M (fun _ => Pi.single j 1) = Pi.single j 1 := by
  funext i
  by_cases hi : i = j
  · subst i
    rw [vector,Pi.single_eq_same,Pi.single_eq_same,sample_const,one_smul]
  rw [vector,Pi.single_eq_of_ne hi,Pi.single_eq_of_ne hi,sample_const,zero_smul]

theorem array_power {B : (ι → ℝ) → (κ → ℝ) →L[ℝ] κ → ℝ}
    (hB : AnalyticAt ℝ B 0) (n : ℕ) (j : κ) :
    vector D M (fun z => (B z ^ n) (Pi.single j 1)) =
      (array D M B ^ n) *ᵥ Pi.single j 1 := by
  induction n with
  | zero =>
    rw [pow_zero,Matrix.one_mulVec]
    simp only [pow_zero]
    exact sampled_single D M j
  | succ n ih =>
    simp only [pow_succ',ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply]
    have ha : AnalyticAt ℝ (fun z => (B z ^ n) (Pi.single j 1)) 0 :=
      analytic_apply (f := fun z => B z ^ n) (hB.pow n) analyticAt_const
    rw [array_apply D M hB ha,ih]
    exact Matrix.mulVec_mulVec (α := Separated.Quotient D M) _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
end
