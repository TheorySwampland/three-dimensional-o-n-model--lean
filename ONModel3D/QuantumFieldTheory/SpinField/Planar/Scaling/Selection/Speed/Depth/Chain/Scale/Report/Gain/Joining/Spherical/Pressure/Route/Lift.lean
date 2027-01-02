module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.MirrorBase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Perturb

/-! An isometric signed sheet of the actual finite trajectory. The layer
identity is imposed on the derivative at zero before tuning. -/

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
    {X : Fin (m+1) → Type} [∀ i, Fintype (X i)]
    {V : Fin (m+1) → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C K s δ e d α ε : ℝ} {G : System V X E Z C}
    {J : F →L[ℝ] W 0} {b : F} {B : ∀ i, W i}

set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 140000

structure Lift (h : Micro F w g Q) (G : System V X E Z C) (J : F →L[ℝ] W 0) (ε α : ℝ) where
  input : (X 0 → E) →L[ℝ] F
  state : ∀ i, V i →L[ℝ] W i.val
  pull : ∀ i, W i.val →L[ℝ] V i
  length : m ≤ N
  cost : ‖input‖ ≤ 1
  isometry : ∀ i x, ‖state i x‖ = ‖x‖
  initial : ∀ x, h.sign (input x) = ε • input x
  fixed : ∀ i x, w.sign i.val (state i x) = ε • state i x
  project : ∀ i x, w.sign i.val x = ε • x → state i (pull i x) = x
  start : ∀ x, state 0 (G.J x) = J (input x)
  transfer : ∀ (i : Fin m) x, state i.succ (G.A i x) =
    α • w.D i.val 0 (state i.castSucc x)

namespace Lift

variable (q : Lift h G J ε α)

theorem bound (x : X 0 → E) : ‖q.input x‖ ≤ ‖x‖ :=
  (q.input.le_of_opNorm_le q.cost x).trans_eq (one_mul _)

theorem state_bound (i : Fin (m+1)) : ‖q.state i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
    (q.isometry i x).le.trans_eq (one_mul _).symm

theorem injective (i : Fin (m+1)) : Function.Injective (q.state i) := by
  intro x y hxy
  apply sub_eq_zero.mp
  rw [← norm_eq_zero,← q.isometry i,map_sub,hxy,sub_self,norm_zero]

theorem restrict {f : (X 0 → E) →L[ℝ] V 0} {T : F →L[ℝ] W 0}
    (hf : ∀ x, q.state 0 (f x) = T (q.input x)) :
    ‖f-G.J‖ ≤ ‖T-J‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [← q.isometry 0,_root_.sub_apply,map_sub,hf,q.start]
  exact ((T-J).le_opNorm (q.input x)).trans
    (mul_le_mul_of_nonneg_left (q.bound x) (norm_nonneg _))

end Lift

structure Reflection (h : Micro F w g Q) where
  low : F ≃ₗᵢ[ℝ] F
  field : ∀ i, W i ≃ₗᵢ[ℝ] W i
  input : ∀ x, ‖x‖ ≤ a.r+a.r → field 0 (h.U x) = h.U (low x)
  step : ∀ i x, field (i+1) (w.T i x) = w.T i (field i x)

structure Respects (q : Lift h G J ε α) (u : G.Action) (t : Reflection h) : Prop where
  input : ∀ x, q.input (u.low 0 x) = t.low (q.input x)
  field : ∀ i x, q.state i (u.high i x) = t.field i.val (q.state i x)

structure Base (h : Micro F w g Q) (t : Reflection h) (b : F) (B : ∀ i, W i) (s : ℝ) :
    Prop extends Tuned h b B where
  size_low : ‖b‖ ≤ s
  size_field : ∀ i ≤ N, ‖B i‖ ≤ ‖a.ρ^2‖^i*s
  mirror : t.low b = b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route
end
