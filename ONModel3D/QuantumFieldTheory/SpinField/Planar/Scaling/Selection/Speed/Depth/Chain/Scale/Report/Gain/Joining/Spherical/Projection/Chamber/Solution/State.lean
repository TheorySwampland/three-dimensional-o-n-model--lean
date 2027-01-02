module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Solution

/-! The inclusion of each projected layer has precisely the indicated
eigenspace as its range, with a contractive inverse on that range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber.Solution

open Atlas (Cell Space)
open Projection.Carrier (State)
open Tower
open Pressure.Grid (canvas)
open scoped Classical

variable {V U E W I Z : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {n b m : ℕ} {a c ρ τ ε k σ e K H α : ℝ}
    {ha : 0 ≤ a} {t : Tower.Path b m c ρ τ} {z : Z → Space}
    {o : Projection.Section E (State W (sheet ε))}
    {A : V →L[ℝ] U}
    {J : (Cell (t.n 0) → U) →L[ℝ] Pressure.Grid.Body (t.n 0) ha E}
    {T : ∀ i : Fin m, Pressure.Grid.Body (t.n i.castSucc) ha E →L[ℝ]
      Pressure.Grid.Body (t.n i.succ) ha E}
    {f : Course I V W} {v : I} {R : E →L[ℝ] E} {R₀ : U →L[ℝ] U}
    (q : Solution ha t z o A J T f v k H K σ e α R R₀)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

abbrev state (i : Fin (m+1)) := inclusion ha q.companion q.bound q.room o (t.n i)

def pull (i : Fin (m+1)) : Pressure.Grid.Body (t.n i) ha E →L[ℝ]
    (field ha q.companion q.bound q.room (t.n i)).V :=
  (lift (canvas (t.n i) ha) o).pull

include q in
theorem input_sign (x : Cell (t.n 0) → V) :
    Projection.bundle (fun _ => R₀) (Projection.bundle (fun _ => A) x) =
      ε • Projection.bundle (fun _ => A) x :=
  funext fun i => q.low (x i)

theorem state_sign (i : Fin (m+1)) (x : (field ha q.companion q.bound q.room (t.n i)).V) :
    each (canvas (t.n i) ha) R (q.state i x) = ε • q.state i x :=
  (lift_signed (c := canvas (t.n i) ha) q.sign q.preserves q.involution).fixed x

theorem project (i : Fin (m+1)) (x : Pressure.Grid.Body (t.n i) ha E)
    (hx : each (canvas (t.n i) ha) R x = ε • x) : q.state i (q.pull i x) = x :=
  (lift_signed (c := canvas (t.n i) ha) q.sign q.preserves q.involution).project q.involution hx

theorem range_iff (i : Fin (m+1)) (x : Pressure.Grid.Body (t.n i) ha E) :
    (∃ y, q.state i y = x) ↔ each (canvas (t.n i) ha) R x = ε • x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact q.state_sign i y
  exact fun hx => ⟨_,q.project i x hx⟩

theorem state_bound (i : Fin (m+1)) : ‖q.state i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun x => (q.isometry i x).le.trans_eq (one_mul _).symm

theorem pull_bound (i : Fin (m+1)) : ‖q.pull i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
    (each_cost (canvas (t.n i) ha) o.pull (q.sign.contract q.preserves q.involution) x).trans_eq
      (one_mul _).symm

end Chamber.Solution

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
