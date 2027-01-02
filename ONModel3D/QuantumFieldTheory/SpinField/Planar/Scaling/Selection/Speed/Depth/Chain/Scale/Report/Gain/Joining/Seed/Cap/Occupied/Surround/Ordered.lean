module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround.Tree

/-! Preserve the amplification and the full open state under a reordering of the measured nodes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround

open Network Network.Flow Network.Flow.Mark Spherical
open QFTInfra.Foundation (Point)
open Mark.Tree (nodes mem_nodes children mem_children Evaluates)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {c : Point 2} {r d b : ℝ}
    {w z : Network.Flow.Family} {R A B : ℝ} {i j : Item}

theorem amount_nodes (hg : Fit G) (hw : Legal G.protect G.ratio.val w.2) :
    ∑ i ∈ nodes w, i.marks = Network.Flow.count w.2 := by
  rw [nodes,Finset.sum_image (Tree.injective hg.one G.ratio_ge hw).injOn]
  rfl

theorem count_eq (hg : Fit G) (hw : Legal G.protect G.ratio.val w.2)
    (hz : Legal G.protect G.ratio.val z.2) (he : nodes w = nodes z) : Network.Flow.count w.2 = Network.Flow.count z.2 := by
  rw [← amount_nodes hg hw,← amount_nodes hg hz,he]

variable [Fintype κ] (s : Mark.Book κ) (L : Mark.Space ℝ →ₗ[ℝ] ℝ)
    (D : Module.End ℝ (κ → ℝ))

theorem state_eq (hg : Fit G) (hw : Legal G.protect G.ratio.val w.2)
    (hz : Legal G.protect G.ratio.val z.2) (he : nodes w = nodes z) :
    s.state L D G w = s.state L D G z := by
  have h := s.evaluates L D hg hw
  rw [he] at h
  exact h.unique (s.evaluates L D hg hz) hg.one G.ratio_ge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround
end
