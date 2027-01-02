module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Station
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A blank input contributes no leg. Every remaining leg lies in the registered ball of its own station. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested Separate)
open Letter.Period.Magnetic.Initial.Place (blank stack_mem)
open Letter.Period.Magnetic.Placement (Layout inside_place)
open Mixed (Graph)
open Slot (Mass Local point scale)
open Pressure.Convolution (Carried)
open Finset
open QFTInfra.Foundation (Point)
open Recovery.Layer.Match
open scoped Classical

variable {κ : Type} {F G : Frame κ} {o : F.Tables} {l : Grade.Gain F o}
    {b u : ℝ} {M : Projection.Registration.Model F} {θ : Wide}
    {k n N₀ : ℕ} {V X : Finset Site}

namespace Priced

theorem occupancy (h : Priced l θ G b M) (hn : 0 < n)
    (L : Layout G u b k) (i : Fin k → Site)
    (hp : ∀ a, L.center a = Stair.point N₀ (i a))
    (hs : ∀ a, 2*(1/(n:ℝ)) + 7/4*((L.scale a).val*u) ≤ M.radius*(1/(n:ℝ)))
    (x : Fin k → Local G u) (hx : ∀ a, i a ∉ X → x a = blank G u) :
    M.Valid Atlas.Cell.center (1/(n:ℝ)) (X.image (assign hn N₀)) (chart (L.assemble x).val) := by
  have hg := h.registered (L.assemble x)
  refine ⟨hg.tuned,hg.safety,hg.internal,hg.small_center,fun j => ?_⟩
  let w := (L.assemble x).val
  change Fin w.1 at j
  have hj : w.2 j ∈ Mark.Tree.nodes w := Mark.Tree.mem_nodes.mpr ⟨j,rfl⟩
  obtain ⟨a,ha⟩ := (stack_mem (L.families x) _).mp hj
  obtain ⟨t,ht⟩ := Mark.Tree.mem_nodes.mp ha
  have hi : i a ∈ X := by
    by_contra hy
    have ht₀ : (L.families x a).1 = 0 := by
      change (x a).val.1 = 0
      rw [hx a hy]
      rfl
    exact Fin.elim0 (Fin.cast ht₀ t)
  refine ⟨assign hn N₀ (i a),mem_image_of_mem _ hi,?_⟩
  have hh : ‖((L.families x a).2 t).center - L.center a‖ +
      G.protect * ((L.families x a).2 t).last G.ratio.val < (L.scale a).val*u :=
    inside_place (x a).property (L.center a) (L.scale a) t
  rw [ht,hp a] at hh
  change dist (Atlas.chart Atlas.north (w.2 j).center) (assign hn N₀ (i a)).center +
    M.guard * (Atlas.unit (w.2 j).center * (w.2 j).last F.ratio.val) ≤ _
  have hd := dist_triangle (Atlas.chart Atlas.north (w.2 j).center)
    (Atlas.chart Atlas.north (Stair.point N₀ (i a))) (assign hn N₀ (i a)).center
  linarith only [hd,assignment hn N₀ (i a),retained h hh,hs a]

end Priced

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
