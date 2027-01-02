module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route.Even

/-! Solve once on the even sheet. Uniqueness fixes the full initial
vector under reflection, before taking any letter or scalar reading. -/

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

variable {t : Reflection h} (hr : Respects q u t)
local notation "r₀" => q.neutral u hs h₀ he

include hr in
theorem reflect_input (x : X 0 → E) (hx : ‖x‖ ≤ s) :
    u.high 0 ((r₀).U x) = (r₀).U (u.low 0 x) := by
  have hx' := (u.low 0).norm_map x
  have ha : ‖q.input x‖ ≤ a.r+a.r :=
    ((q.bound _).trans hx).trans (hs.trans (le_add_of_nonneg_right P.radius.le))
  apply q.injective 0
  rw [hr.field]
  have hh (y : X 0 → E) (hy : ‖y‖ ≤ s) :
      q.state 0 ((r₀).U y) = h.U (q.input y) := (r₀).initial y hy
  rw [hh x hx,hh _ (hx'.le.trans hx),hr.input]
  exact t.input _ ha

include hr in
theorem reflect_layer (j : Fin N) (x : V j.castSucc) (hx : ‖x‖ ≤ s) :
    u.high j.succ ((r₀).T j x) = (r₀).T j (u.high j.castSucc x) := by
  apply q.injective j.succ
  rw [hr.field]
  have hh (y : V j.castSucc) (hy : ‖y‖ ≤ s) :
      q.state j.succ ((r₀).T j y) = w.T j.val (q.state j.castSucc y) := (r₀).layer j y hy
  rw [hh x hx,hh _ (((u.high _).norm_map x).le.trans hx),hr.field]
  exact t.step j.val _

variable [∀ i, CompleteSpace (V i)] [CompleteSpace E]

include h₀ he hr in
theorem solved (hc : G.Control (a.ρ^2)) (k : Response.Margin C P.C a.r (a.ρ^2) s δ e)
    (hp : s ≤ P.C) (hu : P.C*s ≤ 1) :
    ∃ b B, Base h t b B s := by
  let r := q.neutral u k.domain h₀ he
  have hst := (u.balanced_control hc).stable
  obtain ⟨c,x,hx,hb,hy⟩ := r.solve hst k
  have hh (i : Fin (N+1)) : ‖x i‖ ≤ ‖a.ρ^2‖^i.val * s := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hy i
  have hm := u.transport.background hx (U' := r.U) (T' := r.T)
    (q.reflect_input u k.domain h₀ he hr c hb) fun i =>
      q.reflect_layer u k.domain h₀ he hr i _ (Neutral.small k.radius.le hy i.castSucc)
  have hi := Locality.equal hst k.nonneg k.inverse (r.input_error k) (r.step_error k)
    hm (((u.low _).norm_map _).le.trans hb) (fun i => ((u.high i).norm_map _).le.trans
      (hh i)) hx hb hh
  refine ⟨q.input c,r.extend x,r.tuned k.radius.le k.domain hp hu hx hb hy,
    (q.bound _).trans hb,?_,(hr.input c).symm.trans (congrArg q.input hi.1)⟩
  intro i il
  let j : Fin (N+1) := ⟨i,Nat.lt_succ_of_le il⟩
  change ‖r.extend x j.val‖ ≤ _
  rw [r.at_level,r.isometry]
  exact hh j

end Lift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route
end
