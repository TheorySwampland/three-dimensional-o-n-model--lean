module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Project

/-! Normalize the true zero-source tangent only after propagating it
along every actual layer. Restricting it to the short sheet commutes
with propagation and reflection. -/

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

open Letter.Packet.Field.Plane (mirrorTest)

variable {t : Reflection h}

structure Field (h : Micro F w g Q) (t : Reflection h) where
  flow : ∀ i, SpinTest 2 →L[ℝ] W i
  sign : ∀ f i, i ≤ N → w.sign i (flow i f) = -flow i f
  layer : ∀ f i, i < N → flow (i+1) f = w.D i 0 (flow i f)
  mirror : ∀ f i, t.field i (flow i f) = flow i (mirrorTest f)

namespace Lift

variable (q : Lift h G J (-1) α) (y : Field h t)

def normalized : SpinTest 2 →L[ℝ] (∀ i, V i) :=
  ContinuousLinearMap.pi fun i => (α^(N-i.val))⁻¹ • ((q.pull i).comp (y.flow i.val))

theorem normalized_apply (f : SpinTest 2) (i : Fin (m+1)) :
    q.state i (q.normalized y f i) = (α^(N-i.val))⁻¹ • y.flow i.val f := by
  change q.state i ((α^(N-i.val))⁻¹ • q.pull i (y.flow i.val f)) = _
  rw [map_smul,q.project i _ ((y.sign f _ ((Nat.le_of_lt_succ i.isLt).trans q.length)).trans
    (neg_one_smul _ _).symm)]

theorem actual (hα : 0 < α) (f : SpinTest 2) (i : Fin (m+1)) :
    α^(N-i.val) • q.state i (q.normalized y f i) = y.flow i.val f := by
  rw [q.normalized_apply,smul_inv_smul₀ (pow_ne_zero _ hα.ne')]

theorem next (hα : 0 < α) (f : SpinTest 2) (i : Fin m) :
    q.normalized y f i.succ = G.A i (q.normalized y f i.castSucc) := by
  apply q.injective i.succ
  have hi := i.isLt.trans_le q.length
  have he : N-i.succ.val+1 = N-i.castSucc.val := by
    change N-(i.val+1)+1 = N-i.val
    omega
  apply (smul_right_injective _ (pow_ne_zero (N-i.succ.val) hα.ne'))
  dsimp only
  erw [q.actual y hα f i.succ,q.transfer i,smul_smul,← pow_succ,he,← map_smul,q.actual y hα f i.castSucc]
  exact y.layer f i.val hi

theorem reversed {u : G.Action} (hu : Respects q u t) (f : SpinTest 2) (i : Fin (m+1)) :
    u.high i (q.normalized y f i) = q.normalized y (mirrorTest f) i := by
  apply q.injective i
  rw [hu.field,q.normalized_apply,q.normalized_apply,map_smul,y.mirror]

theorem extends_sector (r : Base h t b B s) (hα : 0 < α) (f : SpinTest 2) (i : ℕ)
    (hi : i ≤ m) : (q.sector r).extend N (q.normalized y f) i = y.flow i f := by
  let j : Fin (m+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  change (q.sector r).extend N _ j.val = _
  rw [Sector.at_level]
  exact q.actual y hα f j

end Lift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route
end
