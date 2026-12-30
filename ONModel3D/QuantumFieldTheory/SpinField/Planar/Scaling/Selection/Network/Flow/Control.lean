module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Channel
import Mathlib.Tactic.NormNum

/-! The common bound that controls all channels up to a given amplification. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open scoped Ring InnerProductSpace

variable {H K W : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {t : H →L[ℝ] H} {f : K →L[ℝ] H} {g : H →L[ℝ] K} {D : K →L[ℝ] K} {L : ℝ}

/-- Symmetry, nonsingular pairing and a bound on the elimination remainder.
This is independent of the eigenspace one chooses to read. -/
structure Control (t : H →L[ℝ] H) (f : K →L[ℝ] H) (g : H →L[ℝ] K) (D : K →L[ℝ] K)
    (L : ℝ) : Prop where
  adjoint : ∀ x y, ⟪t x,y⟫_ℝ = ⟪x,t y⟫_ℝ
  dual : D.comp (g.comp f) = 1
  dual' : (g.comp f).comp D = 1
  contract : L * ‖t * (1 - f.comp (D.comp g))‖ ≤ 1/2

namespace Control

variable (h : Control t f g D L)

include h

theorem unit : IsUnit (g.comp f) := ⟨⟨_,D,h.dual',h.dual⟩,rfl⟩

theorem inverse : D = (g.comp f)⁻¹ʳ := by
  have hd : D * g.comp f = 1 := h.dual
  calc
    _ = D * (g.comp f * (g.comp f)⁻¹ʳ) := by rw [Ring.mul_inverse_cancel _ h.unit,mul_one]
    _ = _ := by rw [← mul_assoc,hd,one_mul]

theorem channel {e : W →L[ℝ] H} {β : ℝ} (hβ : 0 ≤ β) (hl : β ≤ L)
    (h₁ : ∀ x, β • t (e x) = e x) (h₂ : ∀ x, β • t x = x → ∃ y, x = e y)
    (h₃ : Function.Injective e) : Channel (β • t) f g D e (1/2) := by
  refine ⟨fun x y => ?_,ContinuousLinearMap.ext h₁,h₂,h₃,h.dual,h.dual',?_,by norm_num⟩
  · rw [_root_.smul_apply,_root_.smul_apply,real_inner_smul_left,
      real_inner_smul_right,h.adjoint]
  rw [smul_mul_assoc,norm_smul,Real.norm_of_nonneg hβ]
  exact (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans h.contract

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
