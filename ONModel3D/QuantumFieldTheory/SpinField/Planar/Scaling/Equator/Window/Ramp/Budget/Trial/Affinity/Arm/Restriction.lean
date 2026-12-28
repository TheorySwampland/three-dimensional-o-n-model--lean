module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Segment

/-! Preserve distinct components on restriction and sum over the removed bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm

open NonGaussian Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open XY.Current (internalBonds)

open Classical

variable {Λ W A U B : Finset Site} {ω : BondState A} {i : Fin 2} {s L : ℕ}

theorem Double.symm (h : Double U B ω i) : Double B U ω i := by
  obtain ⟨x, hx, y, hy, hn, ⟨z, hz, hxz⟩, w, hw, hyw⟩ := h
  exact ⟨z, hz, w, hw,
    fun hzw => hn (Band.trans hxz (Band.trans hzw (Band.symm hyw))),
    ⟨x, hx, Band.symm hxz⟩, y, hy, Band.symm hyw⟩

theorem loss_swap (Λ A U B : Finset Site) : loss Λ A U B = loss Λ A B U := by
  have h : Bad (A := A) U B = Bad B U := funext fun _ => propext
    ⟨fun h i => (h i).symm, fun h i => (h i).symm⟩
  unfold loss
  rw [h]

theorem Double.restrict (h : Double U B ω i) (hW : W ⊆ A)
    (hs : 1 ≤ s) (hL : s < L) (hw : box L \ box (s - 1) ⊆ W)
    (hu : U ⊆ box (s - 1)) (hb : ∀ y ∈ B, y ∉ box (L - 1)) :
    Double (cubeWall s) (cubeWall L) (Band.subtable hW ω) i := by
  obtain ⟨x, hx, y, hy, hn, ⟨z, hz, hxz⟩, w, hw', hyw⟩ := h
  obtain ⟨a, ha, hxa, h₁⟩ := segment hW hxz hs hL hw (hu hx) (hb _ hz)
  obtain ⟨b, hb', hyb, h₂⟩ := segment hW hyw hs hL hw (hu hy) (hb _ hw')
  exact ⟨a, ha, b, hb', fun hab =>
    hn (Band.trans hxa (Band.trans (lift_segment hW hab) (Band.symm hyb))), h₁, h₂⟩

theorem loss_le_one (Λ A U B : Finset Site) : loss Λ A U B ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (Bad U B) _)
    (fun ω _ _ => Band.weight_nonneg (XY.freeLaw betaChi Λ) ω)).trans_eq (Band.total _ _)

theorem loss_restrict (Λ : Finset Site) (hW : W ⊆ A)
    (hs : 1 ≤ s) (hL : s < L) (hw : box L \ box (s - 1) ⊆ W)
    (hu : U ⊆ box (s - 1)) (hb : ∀ y ∈ B, y ∉ box (L - 1)) :
    loss Λ A U B ≤ loss Λ W (cubeWall s) (cubeWall L) := by
  let μ := XY.freeLaw betaChi Λ
  change _ ≤ ∑ ω : BondState W with Bad (cubeWall s) (cubeWall L) ω, Band.weight μ ω
  rw [Band.marginal hW μ (Bad (cubeWall s) (cubeWall L))]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => Band.weight_nonneg μ ω
  intro ω hω
  have hp : Bad U B ω := (Finset.mem_filter.mp hω).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (hp i).restrict hW hs hL hw hu hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm
end
