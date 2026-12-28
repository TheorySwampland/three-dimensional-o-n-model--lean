module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.FK.Total

/-! The cost of linking two terminal sets in a single coordinate. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Crossing

open Stress.Fixed.Gap.Arm Stress.Fixed.Gap.Arm.Tail
open Stress.Fixed.Construction.WallGate.Angle Uncolored.Tail
open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

/-- With the two terminal signs opposed, a crossing has no compatible
assignment. Choosing the entire graph as the uninspected part removes
the conditioning in the single-history estimate. -/
theorem across_le (g : NonGaussian.Bridge.Graph V E) {J : E → ℝ} (hJ : 0 ≤ J)
    {S T : Finset V} (hd : Disjoint S T) {C : ℝ}
    (hp : ∀ t : ℝ, 0 < t →
      cross g.left g.right J (pinField S t) (pinField T t) ≤ C) :
    FK.total g.left g.right J (Colour.Across g (· ∈ S) (· ∈ T)) ≤
      2 * C * FK.total g.left g.right J (fun _ => True) := by
  let M := univ \ (S ∪ T)
  have hms : Disjoint M S := disjoint_left.mpr fun _ hm hs =>
    (mem_sdiff.mp hm).2 (mem_union_left _ hs)
  have hmt : Disjoint M T := disjoint_left.mpr fun _ hm ht =>
    (mem_sdiff.mp hm).2 (mem_union_right _ ht)
  have cover (x : V) : x ∈ M ∪ S ∪ T := by
    simp only [M, mem_union, mem_sdiff, mem_univ]
    tauto
  let P := Colour.Across g (· ∈ S) (· ∈ T)
  have hh : (fun b => True ∧ P b) = P := by ext; simp
  change FK.total _ _ J P ≤ _
  rw [← hh]
  refine FK.total_le (R := fun _ => True) (P := P) (H := fun _ => True)
    hJ hms hmt hd (fun _ _ => ⟨cover _, cover _⟩) hp (fun _ _ => Iff.rfl) ?_ ?_
  · exact fun _ _ _ hn => (hn rfl).elim
  · rintro b d _ ⟨x,y,hx,hy,hxy⟩ ⟨c,hc⟩
    have h := hxy (signPut M (fun w => decide (w ∈ T)) c) hc
    have hx' := disjoint_right.mp hms hx
    have hy' := disjoint_right.mp hmt hy
    simp [signPut, hx', hy', hy, disjoint_left.mp hd hx] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Crossing
end
