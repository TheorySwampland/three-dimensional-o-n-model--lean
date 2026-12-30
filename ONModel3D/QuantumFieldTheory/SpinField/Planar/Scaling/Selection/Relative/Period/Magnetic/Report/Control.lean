module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A small residual estimate and a scalar trial imply contraction
on a closed neighborhood of the initial alphabet vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report.Comparison

open Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E →L[ℝ] ℝ} {a r M K δ ε : ℝ}
open Speed.Depth.Chain.Lookup.Symmetry

variable {T : Trial L a} {A : ℝ → E} {B G : E → E}

variable (h : Comparison T A B G r K δ) (ht : T.Tolerance r K δ ε)
include h

theorem norm_difference {x y : E} (hx : x ∈ domain L a r (T.radius r K))
    (hy : y ∈ domain L a r (T.radius r K)) :
    ‖G x - G y‖ ≤ K * ‖L (x-y)‖ + δ * ‖x-y‖ := by
  rw [h.model,h.model,add_sub_add_comm,map_sub,Real.norm_eq_abs,mul_comm K,mul_comm δ]
  exact (norm_add_le _ _).trans
    (add_le_add (h.main _ _ hx.2 hy.2).diff (h.rest x y hx.1 hy.1).diff)

include ht

theorem scalar_difference {x y : E} (hx : x ∈ domain L a r (T.radius r K))
    (hy : y ∈ domain L a r (T.radius r K)) :
    ‖L (G x - G y)‖ ≤ 1/4 * ‖L (x-y)‖ + ‖L‖ * δ * ‖x-y‖ := by
  rw [h.model,h.model,add_sub_add_comm,map_add,map_sub,map_sub,map_sub,
    Real.norm_eq_abs,Real.norm_eq_abs]
  exact (abs_add_le _ _).trans (add_le_add (h.slope ht hx.2 hy.2) (h.error_pair hx.1 hy.1))

theorem gain {x y : E} (hx : x ∈ domain L a r (T.radius r K))
    (hy : y ∈ domain L a r (T.radius r K)) :
    gauge L ε (G x - G y) ≤ 1/2 * gauge L ε (x-y) := by
  refine (add_le_add (h.scalar_difference ht hx hy)
    (mul_le_mul_of_nonneg_left (h.norm_difference hx hy) ht.pos.le)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right ht.scalar (norm_nonneg (L (x-y)))
  have h₂ := mul_le_mul_of_nonneg_right ht.error (norm_nonneg (x-y))
  unfold gauge
  linarith only [h₁,h₂,norm_nonneg (L (x-y))]

theorem contract : Contract G (domain L a r (T.radius r K)) L ε :=
  ⟨ht.pos,domain_closed _ _ _ _,fun _ hx => h.inside ht hx,fun _ hx _ hy => h.gain ht hx hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report.Comparison
end
