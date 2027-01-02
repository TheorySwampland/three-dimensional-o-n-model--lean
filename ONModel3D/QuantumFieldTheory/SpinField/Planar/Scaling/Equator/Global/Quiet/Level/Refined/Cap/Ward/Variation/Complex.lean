module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Variation.Law
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring

/-! Complex magnetic readings are determined by two real pairings.
No differentiability in operator norm is needed for either reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Variation

open Filter Set
open scoped Topology RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {A B : ℝ → E →L[ℝ] E} {a b : E →L[ℝ] E} {x : ℝ → E} {y : E}
local notation "L₀" => 𝓝[≠] (0:ℝ)

attribute [local instance] InnerProductSpace.complexToReal
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem complex (P : E →L[ℝ] H) (u : H)
    (h : ∀ z, Symmetric (fun t => ⟪z,x t⟫) ⟪z,y⟫) :
    Symmetric (fun t => inner ℂ u (P (x t))) (inner ℂ u (P y)) := by
  have he (z : E) : inner ℂ u (P z) =
      (⟪P.adjoint u,z⟫ : ℂ) + (⟪P.adjoint (Complex.I • u),z⟫ : ℂ)*Complex.I := by
    rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,
      real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,inner_smul_left,
      Complex.conj_I,neg_mul]
    change inner ℂ u (P z) = ((inner ℂ u (P z)).re : ℂ) +
      ((-(Complex.I * inner ℂ u (P z))).re : ℂ) * Complex.I
    rw [Complex.neg_re,Complex.I_mul_re,neg_neg,Complex.re_add_im]
  have h₁ := (h (P.adjoint u)).map Complex.ofRealCLM
  have h₂ := (h (P.adjoint (Complex.I • u))).map Complex.ofRealCLM
  have he' := (show Tendsto _ _ _ from h₁).add
    ((show Tendsto _ _ _ from h₂).mul_const Complex.I)
  rw [he y]
  refine he'.congr fun t => ?_
  simp only [center,Complex.ofRealCLM_apply,he,Complex.real_smul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Variation
end
