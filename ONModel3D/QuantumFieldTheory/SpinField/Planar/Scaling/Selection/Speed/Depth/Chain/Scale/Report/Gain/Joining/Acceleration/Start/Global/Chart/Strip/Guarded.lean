module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Clipped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Observable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Pair
import Mathlib.Tactic.Linarith

/-! For every pending observation retain a lower bound on its distance or height relative to the protected diagram. This bound passes to the pieces kept inside an old wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Strip

open Network Network.Flow
open Network.Flow.Mark (Book)
open Critical (Spacing)
open Spherical
open Spherical.Mixed (Graph)
open scoped Classical

variable {κ : Type} {F : Frame κ}
    {B : Spacing} {a b c d : ℕ} {t : Item} {D : ℝ}

set_option maxHeartbeats 700000

open Spherical.Projection.Registration (Model)
open Seed.Cap.Occupied.History (Cloud)
variable {M : Model F} {u v g : Graph} {p : Cloud}

def Guarded (M : Model F) (p : Cloud) (g : Graph) : Prop :=
  ∀ i j, M.guard * g.finalScale F.ratio.val i ≤
    32 * max (dist (g.point i) (p.point j)) (p.height j)

theorem measurable_guarded (M : Model F) (p : Cloud) :
    MeasurableSet {g : Graph | Guarded M p g} := by
  apply Graph.measurable_pred
  intro n
  change MeasurableSet {x : Graph.Input n | ∀ i : Fin n, ∀ j : p.I,
    M.guard * (Graph.assemble n x).finalScale F.ratio.val i ≤
      32 * max (dist ((Graph.assemble n x).point i) (p.point j)) (p.height j)}
  rw [Set.ofPred_forall]
  refine .iInter fun i => ?_
  rw [Set.ofPred_forall]
  exact .iInter fun j => measurableSet_le ((Graph.measurable_final _ i).const_mul _)
    ((((Graph.measurable_point i).dist measurable_const).max measurable_const).const_mul _)

theorem Guarded.children (h : Guarded M p g)
    (hr : ∀ i, ∃ j, 32 * dist (g.point j) (v.point i) +
      M.guard * v.finalScale F.ratio.val i ≤ M.guard * g.finalScale F.ratio.val j) :
    Guarded M p v := by
  intro i k
  obtain ⟨j,hj⟩ := hr i
  have hm : max (dist (g.point j) (p.point k)) (p.height k) ≤
      dist (g.point j) (v.point i) + max (dist (v.point i) (p.point k)) (p.height k) :=
    max_le ((dist_triangle _ _ _).trans (add_le_add le_rfl (le_max_left ..)))
      ((le_max_right ..).trans (le_add_of_nonneg_left dist_nonneg))
  linarith only [hj,h j k,hm]

theorem Guarded.union (hg : Guarded M p g) (hu : Guarded M p u) :
    Guarded M p (Spherical.Projection.Registration.Patch.union g u) := by
  let x := Spherical.Projection.Registration.Patch.pair g u
  have hx (b : Bool) : Guarded M p (x b) := by
    cases b
    · exact hg
    exact hu
  intro i j
  obtain ⟨⟨b,k⟩,rfl⟩ := (Spherical.Projection.Registration.position x).surjective i
  change M.guard * (Spherical.Projection.Registration.pool x).finalScale _ _ ≤
    32 * max (dist ((Spherical.Projection.Registration.pool x).point _) _) _
  rw [Spherical.Projection.Registration.pool_final,
    Spherical.Projection.Registration.pool_point]
  exact hx b k j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Strip
end
