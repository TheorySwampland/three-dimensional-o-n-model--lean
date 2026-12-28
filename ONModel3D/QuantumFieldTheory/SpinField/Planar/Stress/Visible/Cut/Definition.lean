module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! A cut between two consecutive lattice cube layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Cut

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist NonGaussian WallGate
open XY.Current (internalBonds mem_internal)

/-- The bonds which survive after deleting all bonds crossing the cube. -/
def edges (D : Finset LatticeBond) (r : ℕ) : Finset LatticeBond :=
  D.filter fun e => e.1 ∈ box r ↔ target e ∈ box r

/-- Both ends of every deleted bond lie in these two layers. -/
def boundary (r : ℕ) : Finset Site := box (r + 1) \ box (r - 1)

variable {D : Finset LatticeBond} {r : ℕ}

theorem edges_subset (D : Finset LatticeBond) (r : ℕ) : edges D r ⊆ D :=
  Finset.filter_subset _ _

theorem mem_edges {e : LatticeBond} :
    e ∈ edges D r ↔ e ∈ D ∧ (e.1 ∈ box r ↔ target e ∈ box r) := Finset.mem_filter

theorem ends (hr : 1 ≤ r) :
    ∀ e ∈ D \ edges D r, e.1 ∈ boundary r ∧ target e ∈ boundary r := by
  intro e he
  obtain ⟨hd, hn⟩ := Finset.mem_sdiff.mp he
  have ho : ¬ (e.1 ∈ box r ↔ target e ∈ box r) :=
    fun h => hn (mem_edges.mpr ⟨hd,h⟩)
  have hi : e ∈ incidentBonds (box r) := mem_incident.mpr (by tauto)
  have hb := Critical.Activation.neighborhood_box r
  obtain ⟨ha,hc⟩ := endpoints_mem hi
  have hs : e ∉ incidentBonds (box (r - 1)) := by
    intro h
    have hm : neighborhood (box (r - 1)) ⊆ box r :=
      (Critical.Activation.neighborhood_box _).trans (Critical.Cut.box_subset (by omega))
    exact ho ⟨fun _ => hm (endpoints_mem h).2, fun _ => hm (endpoints_mem h).1⟩
  rw [mem_incident] at hs
  exact ⟨Finset.mem_sdiff.mpr ⟨hb ha, (not_or.mp hs).1⟩,
    Finset.mem_sdiff.mpr ⟨hb hc, (not_or.mp hs).2⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Cut
end
