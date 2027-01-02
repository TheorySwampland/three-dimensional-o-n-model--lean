module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Solution.State

/-! Exponential weights and the actual spatial involution commute with
the signed state embeddings at every mesh width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

section

variable {X : Type} (c : Canvas X) {E W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem each_change (f : E →L[ℝ] W) (r : X → ℝ) (x : Body c E) :
    each c f (c.change (fun _ => E) r x) = c.change (fun _ => W) r (each c f x) := by
  refine c.equal ℝ (fun _ => W) fun i hi => ?_
  rw [each_at _ _ _ hi,c.change_apply,c.change_apply,each_at _ _ _ hi,map_smul]

end

namespace Solution

section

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

theorem state_weight (l : Z) (i : Fin (m+1)) (x : (field ha q.companion q.bound q.room (t.n i)).V) :
    q.state i (q.system.P l i x) =
      (canvas (t.n i) ha).change (fun _ => E) (q.system.r l i) (q.state i x) := by
  rw [q.weight]
  exact each_change (canvas (t.n i) ha) o.push (q.system.r l i) x

end

open Atlas (Cell Space)
open Projection.Carrier (State)
open Tower
open Pressure.Grid (canvas)
open scoped Classical

variable {V U W I Z : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {n b m : ℕ} {a c ρ τ ε k σ e K H α : ℝ}
    {ha : 0 ≤ a} {t : Tower.Path b m c ρ τ} {z : Z → Space}
    {κ : Type} {F : Network.Flow.Frame κ} {u : ℝ}
    {o : Projection.Section (Network.Flow.Slot.Mass F u) W} {h : ε^2 = 1}

local notation "E" => Network.Flow.Slot.Mass F u
local notation "G" => Carrier.Common E

variable {A : V →L[ℝ] U}
    {J : (Cell (t.n 0) → U) →L[ℝ] Pressure.Grid.Body (t.n 0) ha
      (Carrier.Common (Network.Flow.Slot.Mass F u))}
    {T : ∀ i : Fin m, Pressure.Grid.Body (t.n i.castSucc) ha
      (Carrier.Common (Network.Flow.Slot.Mass F u)) →L[ℝ]
      Pressure.Grid.Body (t.n i.succ) ha (Carrier.Common (Network.Flow.Slot.Mass F u))}
    {f : Course I V W} {v : I}
    {R : Carrier.Common (Network.Flow.Slot.Mass F u) →L[ℝ]
      Carrier.Common (Network.Flow.Slot.Mass F u)} {R₀ : U →L[ℝ] U}
    (q : Solution ha t z (split o h) A J T f v k H K σ e α R R₀)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

open Pressure.Grid.Orbit (spatial)

theorem state_mirror (i : Fin (m+1)) (x : (field ha q.companion q.bound q.room (t.n i)).V) :
    q.state i ((q.mirror.turn i).isometry x) =
      (spatial (t.n i) ha E).isometry (q.state i x) := by
  rw [q.direction]
  exact reflect_each (permutation ha W ε (t.n i)) (spatial (t.n i) ha E)
    (split o h).push (fun _ _ => include_reflect o h) x

end Solution

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
