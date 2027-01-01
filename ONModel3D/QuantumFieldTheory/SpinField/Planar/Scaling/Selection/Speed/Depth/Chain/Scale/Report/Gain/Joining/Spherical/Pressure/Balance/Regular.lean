module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Actual
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith

/-! Averaging the physical transfer with its spatial conjugate preserves
the real derivative and Lipschitz budgets at all orders needed for tuning. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance

open Reference Reference.Tuning Finset Translation.Vacuum
open Real (exp)
open scoped Classical

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (I : V ≃ₗᵢ[ℝ] V) (J : W ≃ₗᵢ[ℝ] W)
    {F : V → W} {D : V → V →L[ℝ] W} {R C L : ℝ}
def push : (V →L[ℝ] W) ≃ₗᵢ[ℝ] (V →L[ℝ] W) where
  toLinearEquiv := (I.symm.toContinuousLinearEquiv.arrowCongr
    J.toContinuousLinearEquiv).toLinearEquiv
  norm_map' f := by
    let g : V →L[ℝ] W := (I.symm.toContinuousLinearEquiv.arrowCongr
      J.toContinuousLinearEquiv) f
    have hg (x : V) : g x = J (f (I x)) := rfl
    change ‖g‖ = ‖f‖
    refine le_antisymm (g.opNorm_le_bound (norm_nonneg _) fun x => ?_)
      (f.opNorm_le_bound (norm_nonneg _) fun x => ?_)
    · rw [hg,J.norm_map]
      exact (f.le_opNorm _).trans_eq (congrArg (‖f‖ * ·) (I.norm_map _))
    have h := g.le_opNorm (I.symm x)
    rwa [hg,I.apply_symm_apply,J.norm_map,I.symm.norm_map] at h

theorem push_apply (f : V →L[ℝ] W) (x : V) : push I J f x = J (f (I x)) := rfl

def mean (F : V → W) (x : V) := (2:ℝ)⁻¹ • (F x + J (F (I x)))

theorem half_bound {x y : W} (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C) :
    ‖(2:ℝ)⁻¹ • (x+y)‖ ≤ C := by
  rw [norm_smul_of_nonneg (inv_nonneg.mpr two_pos.le)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hx hy))
    (inv_nonneg.mpr two_pos.le)).trans ?_
  linarith

theorem bound (h : ∀ x, ‖x‖ ≤ R → ‖F x‖ ≤ C) {x : V} (hx : ‖x‖ ≤ R) :
    ‖mean I J F x‖ ≤ C :=
  half_bound (h _ hx) ((J.norm_map _).trans_le (h _ ((I.norm_map _).trans_le hx)))

theorem variation (h : ∀ x, ‖x‖ ≤ R → ∀ y, ‖y‖ ≤ R → ‖F x - F y‖ ≤ C * ‖x-y‖)
    {x y : V} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖mean I J F x - mean I J F y‖ ≤ C * ‖x-y‖ := by
  rw [mean,mean,← smul_sub,add_sub_add_comm,← map_sub]
  refine half_bound (h _ hx _ hy) ?_
  rw [J.norm_map]
  have hv := h _ ((I.norm_map _).trans_le hx) _ ((I.norm_map _).trans_le hy)
  rwa [← map_sub,I.norm_map] at hv

theorem derivative (h : ∀ x, ‖x‖ ≤ R → HasFDerivAt F (D x) x)
    (x : V) (hx : ‖x‖ ≤ R) :
    HasFDerivAt (mean I J F) (mean I (push I J) D x) x := by
  have hi := h (I x) ((I.norm_map _).trans_le hx)
  exact ((h x hx).add (J.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
    (hi.comp x I.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt))).const_smul (2:ℝ)⁻¹

theorem regular (h : Regular F D R C) : Regular (mean I J F) (mean I (push I J) D) R C := by
  obtain ⟨A,hA,hL⟩ := h.second
  refine ⟨h.radius,h.nonneg,derivative I J h.first,mean I (push I (push I J)) A,
    fun x hx => ⟨?_,?_⟩,fun _ hx _ hy => variation I _ hL hx hy⟩
  · exact derivative I _ (fun x hx => (hA x hx).1) x hx
  exact bound I _ (fun x hx => (hA x hx).2) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance
end
