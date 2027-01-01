module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Action
import Mathlib.Tactic.Ring

/-! Compare the actual odd input to the exact right inverse,
accounting for the error in the uncorrected microscopic projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Boundary Reference.Locality
open Spherical.Projection (System)
open scoped Topology Classical

variable {m : ℕ} {X : Fin (m+1) → Type*} [∀ i, Fintype (X i)]
    {V : Fin (m+1) → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ C K r s δ e : ℝ}
    {G : System V X E Z C} {J : (X 0 → E) →L[ℝ] V 0}
    {L : ∀ j : Fin m, V j.castSucc →L[ℝ] V j.succ}

structure Perturb (G : System V X E Z C) (J : (X 0 → E) →L[ℝ] V 0)
    (L : ∀ j : Fin m, V j.castSucc →L[ℝ] V j.succ)
    (ρ K s e : ℝ) : Prop where
  control : G.Control ρ
  inlet : ‖J - G.J‖ + ‖G.J‖ * (‖1 - (G.Q 0).comp G.J‖ * 2) ≤ K*s+e
  layer : ∀ j, ‖L j - G.A j‖ ≤ K * (‖ρ‖ ^ j.val*s)
  source : ∀ z, ‖conjugate (G.W z 0) (G.P z 0) (J - G.J)‖ +
    ‖G.J‖ * (‖1 - (G.Q 0).comp G.J‖ * 2) ≤ K*s+e
  spatial : ∀ z (j : Fin m) x, ‖G.P z j.succ ((L j - G.A j) x)‖ ≤
    K * (‖ρ‖ ^ j.val*s) * ‖G.P z j.castSucc x‖

namespace Perturb

variable (h : Perturb G J L ρ K s e) (k : Response.Margin C K r ρ s δ e)

include k in
theorem height (i : Fin m) : K * (‖ρ‖ ^ i.val*s) ≤ ‖ρ‖ ^ i.succ.val * δ := by
  rw [Fin.val_succ,pow_succ]
  refine le_trans (le_of_eq ?_)
    (le_trans (mul_le_mul_of_nonneg_left k.layer (pow_nonneg (norm_nonneg ρ) i.val))
      (le_of_eq (mul_assoc _ _ _).symm))
  ring

include h k in
theorem odd : Odd G.chain J L ρ C δ := by
  refine ⟨h.control.stable,k.nonneg,k.inverse,?_,fun j => (h.layer j).trans (height k j)⟩
  exact (norm_sub_le_norm_sub_add_norm_sub J G.J (G.chain.B 0)).trans
    ((add_le_add le_rfl G.error).trans (h.inlet.trans k.input))

end Perturb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
