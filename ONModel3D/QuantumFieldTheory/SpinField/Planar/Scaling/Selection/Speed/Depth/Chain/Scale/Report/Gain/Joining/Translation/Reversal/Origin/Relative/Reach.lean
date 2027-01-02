module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Relative.Geometry

/-! The degree condition and the vanishing of unused components turn the whole order into a sum over attached subsets. All remaining subsets lie outside a common collar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar.Interaction.Boundary

open Finset
open Joining.Precision.Partition (free free_disjoint)
open Shield.Frontier.Letter (Attached)
open scoped Classical

variable {N : Site → Finset Site} {X Y Z L A B C D U W : Finset Site} {m n : ℕ}
open Precision.Circuit.Board (RoomFor)
open Stress.Fixed.Construction.Mesh.Root (embed)
variable {d : ℕ} {r u : ℝ}
    (hr : 0 < r) (hd : u+u ≤ r*d) (hz : Disjoint Z W)

theorem old_inside (hU : U ⊆ W) (hD : D ⊆ unchanged d Z W U) :
    U ∪ D ⊆ W := union_subset hU (hD.trans (unchanged_inside ..))

theorem outside_new (hY : Y ⊆ W) (ha : A ⊆ Y) :
    A ⊆ W \ (Y \ A) := fun _ hi =>
  mem_sdiff.mpr ⟨hY (ha hi),fun h => (mem_sdiff.mp h).2 hi⟩

include hr hd in
theorem old_room (hD : D ⊆ unchanged d Z W U) (A : Finset Site) :
    RoomFor r u u u (U \ A) D (U \ A ∪ D) :=
  ⟨subset_union_left,subset_union_right,le_rfl,le_rfl,
    fun i hi => gap hr hd hD i (mem_union_left _ (mem_sdiff.mp hi).1)⟩

include hr hd hz in
theorem anchored (n : ℕ) (f : Finset Site → Finset Site → ℝ)
    (hf : ∀ B ⊆ W, ∀ A ∈ limited (W \ B) n, f B A ≠ 0 → Reached r u Z B A) :
    (∑ B ∈ W.powerset, ∑ A ∈ limited (W \ B) n, f B A) =
      ∑ U ∈ regions d Z W, ∑ A ∈ limited U n,
        ∑ D ∈ (unchanged d Z W U).powerset, f (U \ A ∪ D) A := by
  refine regroup (vicinity d) (first d Z) W n f ?_
  intro U hU D hD A hA ha
  obtain ⟨h₁,h₂⟩ := mem_limited.mp hA
  have hY := old_inside (mem_attached.mp hU).1 hD
  by_contra hne
  exact ha (active_inside hr hd hz hD h₁ (hf _ (sdiff_subset.trans hY) _
    (mem_limited.mpr ⟨outside_new hY h₁,h₂⟩) hne))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar.Interaction.Boundary
end
