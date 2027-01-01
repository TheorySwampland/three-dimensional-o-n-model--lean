module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Preserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Tube

/-! The original vector of mark counts gives one branch order in
both charts. A branch uses the same source index on either side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Magnetic
open Speed.Depth.Radial.Magnetic.Word
open QFTInfra.Foundation (radius)
namespace Graph

variable {g : Graph} {A B d : ℝ} {z w : Atlas.Space}
local notation "P₀" => kinds g.word

theorem same_kinds (g : Graph) (z : Atlas.Space) :
    kinds (g.place z) = kinds g.word := funext fun _ => marks _ _ _

theorem by_index (v : Family) {P : Fin v.1 → ℕ} (he : kinds v = P)
    (i : Diagram.Branch (form P)) :
    Tree.item (draw P v.2) i = v.2 (owner P (Diagram.first i)) := by
  subst P
  exact Tree.item_draw _ _

theorem Protected.schedule (hp : g.Protected d B)
    (hc : g.Clearance (d/2) B w) (ht : g.Clearance (d/2) B z)
    (hd : 16*A ≤ d) (ha : 1 ≤ A) (hb : 1 ≤ B) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) :
    Borel.order A B (draw (P₀) (g.place z).2) = Borel.order A B (draw (P₀) (g.place w).2) := by
  funext i j
  unfold Borel.order
  have he : Diagram.BranchInside A B (draw (P₀) (g.place z).2) i j ↔
      Diagram.BranchInside A B (draw (P₀) (g.place w).2) i j := by
    erw [← Tree.item_within,← Tree.item_within,
      by_index _ (g.same_kinds z),by_index _ (g.same_kinds z),
      by_index _ (g.same_kinds w),by_index _ (g.same_kinds w)]
    exact hp.compare hc ht hd ha hb hw hz
  simp only [he]

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
