module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Jet.Action
import Mathlib.Tactic.Module

/-! # Commuting the insertion and magnetic generators -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet

open Filter Tier Grading QFTInfra.Foundation
open Tier.Ward (Velocity)
open scoped ContDiff InnerProductSpace Topology Classical

variable {W H : Type} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open VectorField

variable (A : Action W) (δ : ℝ) (v w : Velocity) (F : Section W H) (x : W)
    {z : Point 2}

theorem derivative (hz : Good z) (u : Point 2) :
    fderiv ℝ ((advance A δ v F).val x) z u =
      fderiv ℝ (F.val (v.act A x)) z u +
      (fderiv ℝ (fderiv ℝ (F.val x)) z u (v.field z) +
        fderiv ℝ (F.val x) z (fderiv ℝ v.field z u)) +
      (rate δ v z • fderiv ℝ (F.val x) z u + fderiv ℝ (rate δ v) z u • F.val x z) := by
  have h₁ := (diff F (v.act A x) hz).hasFDerivAt
  have h₂ := (((smooth F x hz).fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.clm_apply (v.smooth.differentiable (by simp) z).hasFDerivAt
  have h₃ := ((smooth_rate δ v).differentiable (by simp) z).hasFDerivAt.fun_smul
    (diff F x hz).hasFDerivAt
  rw [(advance_near A δ v F x hz).fderiv_eq]
  unfold value
  rw [((h₁.fun_add h₂).fun_add h₃).fderiv]
  simp [add_comm]

def changeRate (δ : ℝ) (v w : Velocity) (z : Point 2) :=
  fderiv ℝ (rate δ v) z (w.field z) - fderiv ℝ (rate δ w) z (v.field z)

theorem commutator (hz : Good z) :
    (advance A δ w (advance A δ v F) - advance A δ v (advance A δ w F)).val x z =
      F.val (v.act A (w.act A x) - w.act A (v.act A x)) z -
      fderiv ℝ (F.val x) z (lieBracket ℝ v.field w.field z) +
      changeRate δ v w z • F.val x z := by
  have hh := (smooth F x hz).isSymmSndFDerivAt (by simp) (v.field z) (w.field z)
  simp only [Submodule.coe_sub,LinearMap.sub_apply,Pi.sub_apply,
    advance_eq _ _ _ _ _ hz,value,derivative _ _ _ _ _ hz,
    lieBracket,map_sub,changeRate,hh]
  module

@[simp] theorem rate_P (i : Fin 3) (z u : Point 2) :
    fderiv ℝ (rate δ (.P i)) z u = 0 := by simp [rate]

@[simp] theorem rate_D (z u : Point 2) :
    fderiv ℝ (rate δ .D) z u = 0 := by simp [rate]

@[simp] theorem rate_M (i j : Fin 3) (z u : Point 2) :
    fderiv ℝ (rate δ (.M i j)) z u = 0 := by simp [rate]

@[simp] theorem rate_K (i : Fin 3) (z u : Point 2) :
    fderiv ℝ (rate δ (.K i)) z u = -2*δ*u i := by
  rw [rate,((hasFDerivAt_apply (𝕜 := ℝ) i z).const_mul (-2*δ)).fderiv]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet
end
