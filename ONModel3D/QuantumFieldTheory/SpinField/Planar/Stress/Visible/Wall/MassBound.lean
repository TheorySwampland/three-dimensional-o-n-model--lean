module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Mass

/-! # Uniform mass bound for a weighted wall -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall


open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist NonGaussian WallGate
open XY.Current (internalBonds mem_internal)

variable {Ω S T : Finset Site} {p r n i : ℕ} {C : ℝ}

private theorem reverse_ratio (o : ↥Ω) (hr : 1 ≤ r) :
    DependsOn (fun z => Tube.weight betaChi o (Cut.edges (internalBonds Ω) r) z /
      Tube.weight betaChi o (internalBonds Ω) z) (region Ω (Cut.boundary r) : Set ↥Ω) := by
  intro z w he
  have hh := Cut.weight_ratio o hr (Finset.Subset.refl (internalBonds Ω)) he
  simpa only [inv_div] using congrArg Inv.inv hh

private theorem outer_away (hp : 1 ≤ p) {x : Site} (hx : x ∈ Cut.boundary (32*p)) :
    2*((8*p : ℕ):ℝ) ≤ ‖x‖ := by
  have h : x ∉ box (2*(8*p)) :=
    fun h => (Finset.mem_sdiff.mp hx).2 (Angle.box_le_box (by omega) h)
  rw [Critical.mem_box_norm] at h
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using (le_of_not_ge h)

/-- The two cuts contribute through a single partition ratio. The cost
is the comparison at the outer bond endpoints when the inner bonds
are deleted from the already cut graph. -/
theorem Budget.mass_estimate (h : Budget C) (o : ↥Ω)
    (hp : 1 ≤ p) (hΩ : box (32*p) ⊆ Ω) :
    (∫ x, mass (induced betaChi o Ω) (layer Ω p) (inside o p) (outside o p) x
      ∂XY.product ↥Ω) ≤ C := by
  have hr : 1 ≤ 8*p := by omega
  have hs : 1 ≤ 32*p := by omega
  have hbox := (Angle.box_le_box (by omega : 16*p ≤ 32*p)).trans hΩ
  have hwall : Screens (induced betaChi o Ω) (layer Ω p) (region Ω (box (16*p)))
      (region Ω (Ω \ box (16*p-1))) := @screens_cube Ω (16*p) o (by omega) hbox
  rw [← Tube.weight_internal] at hwall

  rw [inside_eq o hΩ,outside_eq o hp hbox,← Tube.weight_internal]
  refine integral_mass_le (good_weight o _) (good_weight o _) (good_weight o _)
    (good_weight o (Cut.edges (Cut.edges (internalBonds Ω) (32*p)) (8*p))) hwall ?_ ?_
    (Cut.weight_two o hr (by omega) _) (Cut.weight_ratio o hs le_rfl) ?_
  · exact (reverse_ratio o hr).mono (Finset.coe_subset.mpr (region_mono
      (Finset.sdiff_subset.trans (Angle.box_le_box (by omega)))))
  · refine (reverse_ratio o hs).mono (Finset.coe_subset.mpr ?_)
    intro x hx
    exact mem_region.mpr (Finset.mem_sdiff.mpr ⟨x.property, fun hw =>
      (Finset.mem_sdiff.mp (mem_region.mp hx)).2 (Angle.box_le_box (by omega) hw)⟩)
  · exact h _ (by omega) Ω o _ (Cut.edges_subset _ _) _
      (fun _ hx => Or.inr (outer_away hp hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall
end
