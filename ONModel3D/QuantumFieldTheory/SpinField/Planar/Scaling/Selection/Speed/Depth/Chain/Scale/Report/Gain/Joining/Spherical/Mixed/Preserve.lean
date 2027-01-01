module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Legal
import Mathlib.Tactic.Linarith

/-! Inside two protected charts every containment relation agrees
with physical enclosure, including nonadjacent branches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

namespace Graph

variable {g : Graph} {w z : Atlas.Space} {A B D : ℝ} {i j : Fin g.word.1}
    {n : ℕ} {e : Fin n → Fin g.word.1}

theorem Protected.select (hp : g.Protected D B) (he : Function.Injective e) :
    (g.select e).Protected D B := fun _ _ hij => hp (he.ne hij)

theorem Clearance.select (hc : g.Clearance D B w) (e : Fin n → Fin g.word.1) :
    (g.select e).Clearance D B w := fun i => hc (e i)

theorem Protected.within (hp : g.Protected D B) (hc : g.Clearance (D/2) B w)
    (hd : 16*A ≤ D) (ha : 1 ≤ A) (hb : 1 ≤ B) (hw : ‖w‖ = 1) :
    Within A B ((g.place w).2 i) ((g.place w).2 j) ↔ g.Enclosed D B i j := by
  refine ⟨?_,fun hx => hx.place hc hd ha hb hw⟩
  intro hx
  have hij : i ≠ j := fun h => (Tree.smaller ha hb hx).ne (congrArg
    (fun t => A*((g.place w).2 t).last B) h)
  rcases hp hij with h|h|h
  · have hu := h.place hc hd ha hb hw
    have hv := mul_pos (one_pos.trans_le ha) (Item.last_pos hb ((g.place w).2 i))
    unfold Within at hx
    unfold Apart at hu
    linarith only [hu,hv,hx,Tree.hole_bound ha hb ((g.place w).2 j)]
  · exact h
  exact ((Tree.smaller ha hb hx).not_ge (Tree.smaller ha hb (h.place hc hd ha hb hw)).le).elim

theorem Protected.compare (hp : g.Protected D B)
    (hc : g.Clearance (D/2) B w) (ht : g.Clearance (D/2) B z)
    (hd : 16*A ≤ D) (ha : 1 ≤ A) (hb : 1 ≤ B) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) :
    Within A B ((g.place z).2 i) ((g.place z).2 j) ↔
      Within A B ((g.place w).2 i) ((g.place w).2 j) :=
  (hp.within ht hd ha hb hz).trans (hp.within hc hd ha hb hw).symm

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
