module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Endpoint.Top

/-! An attached magnetic leaf is the only additional sign on a point chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Endpoint

open Finset Network Network.Flow
open Mark.Tree (nodes nodes_join)
open Mark.Orbit (polarity)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Calibration.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Network.Flow.Frame (unit)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {g : Group3}
    {i j : Fin F.ends.count} {a : Spacing} {n : ℕ}

theorem leaf_nodes (g : Group3) (a : Spacing) (c : Fin 2) :
    (nodes (leaf ((0,a),c))).image (Cube.item g) = nodes (leaf ((0,a),g.2.perm c)) := by
  have h : Cube.family g (leaf ((0,a),c)) = leaf ((0,a),g.2.perm c) :=
    Sigma.ext rfl (heq_of_eq (funext fun _ =>
      congrArg Sum.inl (Prod.ext (map_zero (point_linear g.1)) rfl)))
  rw [← Cube.nodes,h]

theorem leaf_sign (g : Group3) (a : Spacing) (c : Fin 2) :
    polarity g.2 (leaf ((0,a),c)) = g.2.sign c := by
  change (∏ _ : Fin 1, g.2.sign c) = _
  simp

theorem point_nodes (T : Tuning κ) (c : Fin 2) (n : ℕ)
    (he : (nodes (F.topWord i unit.2)).image (Cube.item g) = nodes (F.topWord j unit.2)) :
    (nodes (F.pointChain T i c n)).image (Cube.item g) =
      nodes (F.pointChain T j (g.2.perm c) n) := by
  rw [Frame.pointChain_eq,Frame.pointChain_eq,nodes_join,nodes_join,nodes_join,nodes_join,
    image_union,image_union,top_nodes _ he,ring_nodes,leaf_nodes]

theorem point_sign (g : Group3) (F : Frame κ) (T : Tuning κ) (i : Fin F.ends.count)
    (c : Fin 2) (n : ℕ) :
    polarity g.2 (F.pointChain T i c n) = polarity g.2 (F.topWord i unit.2) * g.2.sign c := by
  rw [Frame.pointChain_eq,polarity_join,polarity_join,ring_sign,one_mul,top_sign,leaf_sign]

theorem present (F : Frame κ) (T : Tuning κ) (i : Fin F.ends.count) (c : Fin 2) (n : ℕ) :
    (F.pointChain T i c n).1 ≠ 0 := by
  rw [Frame.pointChain_eq]
  simp only [Flow.join,leaf]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Endpoint
end
