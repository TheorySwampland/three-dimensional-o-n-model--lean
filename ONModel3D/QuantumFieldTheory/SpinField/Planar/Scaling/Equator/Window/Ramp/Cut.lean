module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Wall
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exact wall severs the two regions even when parts of
both are pinned. The proof is the finite DLR entropy decomposition
on the interior, first with and then without the additional exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset
open Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian PhaseDiagram Stress.Fixed.Construction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {c : Site}
    {J P Q V : Finset Site} {r : ℕ}

theorem cut (hν : IsFreeBoundaryState betaChi ν) (hq : Disjoint V Q)
    (hn : neighborhood V ⊆ J ∪ V) : Layer.cmi ν J V Q = 0 := by
  have e (K : Finset Site) (h : J ⊆ K) :
      Layer.marginalEntropy ν (K ∪ V) =
        Layer.marginalEntropy ν K + Layer.E ν (V \ K) := by
    have sub : (K ∪ V) \ K ⊆ V := (union_sdiff_left K V).subset.trans sdiff_subset
    rw [Layer.Ramp.entropy hν subset_union_left
      ((Layer.Ramp.neighbors sub).trans (hn.trans (union_subset_union h (Subset.refl _)))),
      union_sdiff_left]
  have he : V \ (J ∪ Q) = V \ J := by
    ext i
    have hi : i ∈ V → i ∉ Q := fun hv => disjoint_left.mp hq hv
    simp only [mem_sdiff, mem_union]
    tauto
  rw [Layer.cmi, e J (Subset.refl _), show J ∪ V ∪ Q = J ∪ Q ∪ V by ac_rfl,
    e (J ∪ Q) subset_union_left, he]
  ring

theorem neighbor_ball (c : Site) (n : ℕ) :
    neighborhood (move c (box n)) ⊆ move c (box (n + 1)) := by
  apply (XY.Current.Packing.neighborhood_move_subset c (box n)).trans
  unfold move
  rw [map_subset_map]
  refine union_subset (Pressure.box_succ _) (union_subset ?_ ?_)
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact (XY.Current.mem_internal.mp (XY.Current.Packing.incident_box n hi)).1
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact (XY.Current.mem_internal.mp (XY.Current.Packing.incident_box n hi)).2

namespace Gap

variable (g : Gap c r J) (T : Table ν)

/-- Fixed J may intersect the entire interior, including the wall. -/
theorem frozen (hν : IsFreeBoundaryState betaChi ν) (h : 1 ≤ g.width * r) :
    cmi T.H (truth g.Q) (truth J ∪ truth g.face) (truth g.P) ≤ 0 := by
  let n := ⌊g.b * r⌋₊ - 1
  let V := move c (box n)
  have hn : n + 1 = ⌊g.b * r⌋₊ := by have := g.radii h; dsimp [n]; omega
  have hv : V ⊆ ball c r g.b :=
    map_subset_map.mpr ((monotone_nat_of_le_succ Pressure.box_succ) (by omega))
  have hx : g.P ⊆ V := g.inside.trans <|
    map_subset_map.mpr ((monotone_nat_of_le_succ Pressure.box_succ)
      (by have := g.radii h; omega))
  have hf : V ∪ g.face = ball c r g.b := by
    change V ∪ (move c (box ⌊g.b * r⌋₊ \ box n)) = _
    unfold move
    rw [Finset.map_sdiff]
    exact union_sdiff_of_subset hv
  have hz : neighborhood V ⊆ J ∪ g.face ∪ V := by
    have he := neighbor_ball c n
    rw [hn] at he
    apply he.trans
    change ball c r g.b ⊆ _
    rw [← hf, show J ∪ g.face ∪ V = J ∪ (V ∪ g.face) by ac_rfl]
    exact subset_union_right
  have hd := (g.outside.mono_right hv).symm
  rw [cmi_symm, ← truth_union]
  apply (T.ssa.cmi_mono (image_mono Sum.inl hx) (Subset.refl _) (truth_disjoint hd)).trans
  exact (T.exact_cost V g.Q (J ∪ g.face)).trans_le (cut hν hd hz).le

/-- It is enough to pay for the exact wall, conditioned on its own
noisy panel. The remaining conditional information is zero. -/
theorem through_face (hν : IsFreeBoundaryState betaChi ν) (h : 1 ≤ g.width * r)
    (s : ℝ) : g.error T (g.screen s) ≤
      cmi T.H (truth g.Q) (truth J ∪ (g.screen s).read) (truth g.face) := by
  have hd : Disjoint g.Q g.face := g.outside.mono_right ((g.face_subset h).trans sdiff_subset)
  have es := reveal T.ssa (truth_disjoint hd) (truth g.P) (truth J ∪ (g.screen s).read)
  rw [error, cmi_symm]
  apply es.trans
  apply add_le_of_nonpos_right
  rw [show truth J ∪ (g.screen s).read ∪ truth g.face =
      truth J ∪ truth g.face ∪ (g.screen s).read by ac_rfl]
  have h0 : cmi T.H (truth g.Q) (truth J ∪ truth g.face ∪ truth g.P)
      (g.screen s).read = 0 := by
    apply T.private_channels
    rw [sites_read]
    exact fun i hi => mem_union_left _ (mem_union_right _ ((mem_truth _ _).mpr hi))
  have hz : (truth g.Q) ∩ (g.screen s).read ⊆ truth J ∪ truth g.face :=
    fun _ hi => False.elim (disjoint_left.mp (truth_read _ _) (mem_inter.mp hi).1
      (mem_inter.mp hi).2)
  apply (T.ssa.cmi_le_chain hz).trans
  rw [union_comm (g.screen s).read, cmi_chain, h0, add_zero]
  exact g.frozen T hν h

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp
end
