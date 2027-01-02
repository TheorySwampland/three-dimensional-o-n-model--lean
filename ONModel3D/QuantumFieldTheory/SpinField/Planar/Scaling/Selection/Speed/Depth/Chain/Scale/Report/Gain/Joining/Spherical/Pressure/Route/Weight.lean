module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route.Odd

/-! The tangent error in the signed coordinates is exactly the original
physical error tested on isometrically included vectors. -/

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

namespace Lift

variable (q : Lift h G J (-1) α) {t : Reflection h} (r : Base h t b B s)

variable (A : Z → F ≃L[ℝ] F) (T : Z → ∀ i, W i ≃L[ℝ] W i)

structure Weights (q : Lift h G J (-1) α) (A : Z → F ≃L[ℝ] F)
    (T : Z → ∀ i, W i ≃L[ℝ] W i) : Prop where
  input : ∀ z x, q.input (G.W z 0 x) = A z (q.input x)
  state : ∀ z i x, q.state i (G.P z i x) = T z i.val (q.state i x)

variable {A T} (p : q.Weights A T)
include r

theorem compare (j : Fin m) (x : V j.castSucc) :
    q.state j.succ ((q.tangent B j - G.A j) x) =
      α • (w.D j.val (B j.val) - w.D j.val 0) (q.state j.castSucc x) := by
  rw [_root_.sub_apply,map_sub,q.tangent_apply r,q.transfer,← smul_sub]
  rfl

theorem slope (hk : ‖α‖ * P.C ≤ K) (j : Fin m) :
    ‖q.tangent B j - G.A j‖ ≤ K * (‖a.ρ^2‖^j.val*s) := by
  have hj : j.val < N := j.isLt.trans_le q.length
  have hx := r.size_field j.val hj.le
  have hh := w.regular j.val hj
  have hp := (mul_nonneg (norm_nonneg _) hh.nonneg).trans hk
  have hb := (r.bound j.val hj.le).1
  have hl := hh.derivative (hb.trans (le_add_of_nonneg_right P.radius.le))
    (by rw [norm_zero]; exact add_nonneg P.radius.le P.radius.le : ‖(0 : W j.val)‖ ≤ a.r+a.r)
  rw [sub_zero] at hl
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hp ((norm_nonneg _).trans hx))
    fun x => ?_
  rw [← q.isometry j.succ,q.compare r,norm_smul]
  apply le_trans (mul_le_mul_of_nonneg_left
    ((w.D j.val (B j.val) - w.D j.val 0).le_of_opNorm_le hl _) (norm_nonneg _))
  rw [q.isometry,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hk hx (norm_nonneg _) hp) (norm_nonneg _)

include p

theorem source (hz : 0 ≤ e)
    (hd : ∀ z x, ‖T z 0 ((h.D b-J) x)‖ ≤ e * ‖A z x‖) (z : Z) :
    ‖conjugate (G.W z 0) (G.P z 0) (q.inlet b-G.J)‖ ≤ e := by
  refine ContinuousLinearMap.opNorm_le_bound _ hz fun x => ?_
  obtain ⟨y,rfl⟩ := (G.W z 0).surjective x
  rw [intertwine,← q.isometry 0,p.state,_root_.sub_apply,map_sub,
    q.inlet_apply r,q.start]
  refine (hd z (q.input y)).trans (mul_le_mul_of_nonneg_left ?_ hz)
  rw [← p.input]
  exact q.bound _

theorem spatial (hk : ‖α‖*δ ≤ K)
    (hd : ∀ z (j : Fin m) (v : W j.val),
      ‖T z (j.val+1) ((w.D j.val (B j.val) - w.D j.val 0) v)‖ ≤
      δ * ‖B j.val‖ * ‖T z j.val v‖)
    (hK : 0 ≤ K) (z : Z) (j : Fin m) (x : V j.castSucc) :
    ‖G.P z j.succ ((q.tangent B j - G.A j) x)‖ ≤
      K * (‖a.ρ^2‖ ^ j.val*s) * ‖G.P z j.castSucc x‖ := by
  rw [← q.isometry j.succ,p.state,q.compare r,map_smul,norm_smul]
  refine (mul_le_mul_of_nonneg_left (hd z j (q.state j.castSucc x))
    (norm_nonneg _)).trans ?_
  rw [← mul_assoc,← mul_assoc,← q.isometry j.castSucc (G.P z _ x),p.state]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hk (r.size_field j.val (j.isLt.trans_le q.length).le)
      (norm_nonneg _) hK) (norm_nonneg _)

end Lift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route
end
