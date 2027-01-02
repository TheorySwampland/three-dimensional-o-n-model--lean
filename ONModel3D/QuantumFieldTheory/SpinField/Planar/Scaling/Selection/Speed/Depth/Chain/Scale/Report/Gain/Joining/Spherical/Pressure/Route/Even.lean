module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route.Lift

/-! Compress the nonlinear evolution on the even eigenspace and keep the
exact injected values, including the physical microscopic error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route

open Reference Reference.Tuning Reference.Boundary Reference.Locality
open Spherical.Projection (System)
open Filter
open scoped Topology Classical

variable {N n m : ℕ} {a : Schedule} {P : Prefix a}
    {W : ℕ → Type} [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Tower W N a.r P.C a.L}
    {I : Type} [Fintype I] {g : Observation.Grid n I}
    {Q : FieldLaw 2} {h : Micro F w g Q}
    {X : Fin (N+1) → Type} [∀ i, Fintype (X i)]
    {V : Fin (N+1) → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C K s δ e d α ε : ℝ} {G : System V X E Z C}
    {J : F →L[ℝ] W 0} {b : F} {B : ∀ i, W i}

set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 140000

namespace Lift

variable (q : Lift h G J 1 1) (u : G.Action)
    (hs : s ≤ a.r) (h₀ : ‖h.U 0‖ ≤ e)
    (he : ‖h.D 0-J‖ + ‖G.J‖ * (‖1-(G.Q 0).comp G.J‖ * 2) ≤ e)

theorem first (x : X 0 → E) : h.sign (q.input x) = q.input x :=
  (q.initial x).trans (one_smul _ _)

theorem even (i : Fin (N+1)) (x : V i) : w.sign i.val (q.state i x) = q.state i x :=
  (q.fixed i x).trans (one_smul _ _)

include he in
theorem changed :
    differenceNorm ((h.D 0).comp q.input) ((q.state 0).comp (u.balanced.chain.B 0)) ≤ e := by
  let A : V 0 →L[ℝ] W 0 := q.state 0
  have hj : A.comp G.J = J.comp q.input := ContinuousLinearMap.ext (q.start)
  have h₁ : ‖(h.D 0).comp q.input - A.comp G.J‖ ≤ ‖h.D 0-J‖ := by
    rw [hj,← ContinuousLinearMap.sub_comp]
    exact ((h.D 0-J).opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) q.cost)
  have h₂ : ‖A.comp G.J - A.comp (u.balanced.chain.B 0)‖ ≤
      ‖G.J‖ * (‖1-(G.Q 0).comp G.J‖ * 2) := by
    rw [← ContinuousLinearMap.comp_sub]
    exact (A.opNorm_comp_le _).trans ((mul_le_of_le_one_left
      (norm_nonneg _) (q.state_bound _)).trans u.balanced.error)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (A.comp G.J) _).trans
    ((add_le_add h₁ h₂).trans he)

def neutral :
    Neutral h u.balanced.chain s e where
  input := q.input
  state := q.state
  bound := q.bound
  fixed := q.first
  isometry := q.isometry
  U x := q.pull 0 (h.U (q.input x))
  T i x := q.pull i.succ (w.T i.val (q.state i.castSucc x))
  initial x hx := q.project 0 _ (by
    exact (h.parity _ (((q.bound x).trans hx).trans
      (hs.trans (le_add_of_nonneg_right P.radius.le)))).trans
        ((congrArg h.U (q.first x)).trans (one_smul _ _).symm))
  layer i x hx := q.project i.succ _ (by
    exact (w.symmetry i.val i.isLt _ (((q.isometry i.castSucc x).le.trans hx).trans
      (hs.trans (le_add_of_nonneg_right P.radius.le)))).trans
        ((congrArg (w.T i.val) (q.even i.castSucc x)).trans (one_smul _ _).symm))
  start := h₀
  change := q.changed u he
  step i := ContinuousLinearMap.ext fun x =>
    ((q.transfer i x).trans (one_smul _ _)).symm

end Lift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route
end
