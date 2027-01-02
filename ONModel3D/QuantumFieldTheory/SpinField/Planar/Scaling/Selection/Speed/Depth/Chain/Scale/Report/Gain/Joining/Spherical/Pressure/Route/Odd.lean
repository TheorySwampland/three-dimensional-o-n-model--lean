module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Sector

/-! Compress the two derivatives on the odd sheet at the tuned
background, keeping the prescribed physical scale on every level. -/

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

def inlet (b : F) := (q.pull 0).comp ((h.D b).comp q.input)

def tangent (B : ∀ i, W i) (j : Fin m) :=
  α • (q.pull j.succ).comp ((w.D j.val (B j.val)).comp (q.state j.castSucc))

theorem minus (x : X 0 → E) : h.sign (q.input x) = -q.input x :=
  (q.initial x).trans (neg_one_smul _ _)

theorem negative (i : Fin (m+1)) (x : V i) : w.sign i.val (q.state i x) = -q.state i x :=
  (q.fixed i x).trans (neg_one_smul _ _)

include r in
theorem inlet_apply (x : X 0 → E) : q.state 0 (q.inlet b x) = h.D b (q.input x) :=
  q.project 0 _ ((r.spin_low _ (q.minus x)).trans (neg_one_smul _ _).symm)

include r in
theorem tangent_apply (j : Fin m) (x : V j.castSucc) :
    q.state j.succ (q.tangent B j x) =
      α • w.D j.val (B j.val) (q.state j.castSucc x) := by
  have hj : j.val < N := j.isLt.trans_le q.length
  rw [tangent,_root_.smul_apply,map_smul]
  exact congrArg (α • ·) (q.project j.succ _
    ((r.spin_field j.val hj _ (q.negative j.castSucc x)).trans (neg_one_smul _ _).symm))

def sector (r : Base h t b B s) :
    Sector (E := fun i => X i → E) (q.tangent B) (q.inlet b) (h.D b) (fun i => w.D i (B i)) α where
  includeInput := q.input
  includeState := q.state
  budget := q.cost
  norm := q.state_bound
  input x := (q.inlet_apply r x).symm
  layer := q.tangent_apply r

variable {u : G.Action} (hu : Respects q u t)

include r hu

theorem inlet_turn (x : X 0 → E) : u.high 0 (q.inlet b x) = q.inlet b (u.low 0 x) := by
  apply q.injective 0
  rw [hu.field,q.inlet_apply r,q.inlet_apply r,hu.input]
  exact r.mirror_low _

theorem tangent_turn (j : Fin m) (x : V j.castSucc) :
    u.high j.succ (q.tangent B j x) = q.tangent B j (u.high j.castSucc x) := by
  apply q.injective j.succ
  rw [hu.field,q.tangent_apply r,q.tangent_apply r,hu.field,map_smul]
  exact congrArg (α • ·) (r.mirror_field j.val (j.isLt.trans_le q.length) _)

end Lift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route
end
