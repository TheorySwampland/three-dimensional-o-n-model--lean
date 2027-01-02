module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Decay.Rate

/-! Repeatedly taking parents shrinks a fixed observation box by at least one lattice spacing per level until the single central site remains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course

open Finset Critical
open Stress.Fixed.Construction.Mesh.Root.Block (width index width_pos)
open Recovery.Layer.Band.Tree (combine index_iff)
open StatisticalMechanics.PhaseDiagram.Decay.Product (card_box)
open scoped Classical
variable {m k K R i j : ℕ} {V : Finset Site}
local notation "W" => (Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ)
set_option maxHeartbeats 750000

theorem smaller (hm : 0 < m) (h : V ⊆ box R) :
    V.image (index 0 m) ⊆ box (R-1) := by
  have hl : R-1 ≤ (R-1)*Stress.Fixed.Construction.Mesh.Root.Block.width m :=
    Nat.le_mul_of_pos_right _ (width_pos _)
  have hu : R ≤ combine (R-1) m := by unfold combine; omega
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact index_iff.mpr (mem_box_norm.mpr
    ((mem_box_norm.mp (h hy)).trans (Nat.cast_le.mpr hu)))

theorem singleton_bound (h : V ⊆ box 0) : V.card ≤ 1 := by
  refine (card_le_card h).trans_eq ?_
  rw [card_box]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
