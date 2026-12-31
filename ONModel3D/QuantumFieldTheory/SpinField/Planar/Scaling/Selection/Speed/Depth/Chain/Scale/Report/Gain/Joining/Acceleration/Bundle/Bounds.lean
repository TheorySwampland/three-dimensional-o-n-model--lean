module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Layer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The singleton budget extends unchanged to arbitrary
bounded spatial arrays. Only the high direction needs the
individual child estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle

open Filter
open scoped Topology


open scoped ENNReal
variable {ι : Type} {F : ι → Type} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {C : ℝ}

variable {I : Type} [Fintype I] {b D γ : ℝ}

namespace Blocks

variable (p : Blocks ι I) (L : I → E →L[ℝ] E)
    (d : Data E U) (he : ∀ j x, d.A j x = ∑ i, L i x)

theorem bounds (hC : 1 ≤ C) (hb : 0 < b) (hc : (Fintype.card I:ℝ) = b^3)
    (hd : d.Bounds C b D γ)
    (hL : ∀ j i x, d.Q j x = 0 → ‖L i x‖ ≤ C*(b^γ)⁻¹*‖x‖) :
    (p.tower L d he).Bounds C b D γ := by
  have h := zero_le_one.trans hC
  refine ⟨fun j => (repeat_bound _ _).trans (hd.read j),
    fun j => (repeat_bound _ _).trans (hd.insert j),?_,
    fun j => (repeat_bound _ _).trans (hd.back j),?_⟩
  · intro j
    refine ContinuousLinearMap.opNorm_le_bound _ h fun x =>
      lp.norm_le_of_forall_le (by positivity) fun y => ?_
    rw [lift_apply]
    exact (d.lift j).le_of_opNorm_le_of_le (hd.lift j)
      (lp.norm_apply_le_norm ENNReal.top_ne_zero x y)
  intro j x hx
  have hz (y : ι) : d.Q j (x y) = 0 := congrArg (fun t : Sheet ι U => t y) hx
  refine lp.norm_le_of_forall_le (by positivity) fun y => ?_
  change ‖p.advance L x y‖ ≤ _
  rw [advance_apply]
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum
    (fun i _ => (hL j i _ (hz (p.child i y))).trans (mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm ENNReal.top_ne_zero x _) (by positivity)))) ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,Real.rpow_sub hb,
    show b^(3:ℝ) = b^3 by norm_cast]
  exact le_of_eq (by ring)

end Blocks

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle
end
