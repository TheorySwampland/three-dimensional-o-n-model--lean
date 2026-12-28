module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Cut.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Weight
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import Mathlib.Tactic.Ring

/-! One cut separates the free graph into two factors. Two cuts on
different layers have no common deleted bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Cut

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist NonGaussian WallGate
open XY.Current (internalBonds mem_internal)

variable {Ω : Finset Site}

theorem edges_edges (D : Finset LatticeBond) (r s : ℕ) :
    edges (edges D r) s = edges (edges D s) r := by
  ext e
  simp only [mem_edges]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩, fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

private theorem internal_left {r : ℕ} (hr : box r ⊆ Ω) :
    internalBonds (box r) ⊆ edges (internalBonds Ω) r := by
  intro e he
  obtain ⟨hx,hy⟩ := mem_internal.mp he
  exact mem_edges.mpr ⟨mem_internal.mpr ⟨hr hx,hr hy⟩, ⟨fun _ => hy,fun _ => hx⟩⟩

private theorem internal_right (Ω : Finset Site) (r : ℕ) :
    edges (internalBonds Ω) r \ internalBonds (box r) = internalBonds (Ω \ box r) := by
  ext e
  simp only [Finset.mem_sdiff, mem_edges, mem_internal]
  tauto

theorem weight_edges (o : ↥Ω) {r : ℕ} (hr : box r ⊆ Ω) :
    Tube.weight betaChi o (edges (internalBonds Ω) r) =
      fun z => induced betaChi o (box r) z * induced betaChi o (Ω \ box r) z := by
  funext z
  have he := Door.weight_sdiff o (internal_left hr) z
  rw [internal_right, Tube.weight_internal, Tube.weight_internal] at he
  exact he.symm

theorem weight_ratio (o : ↥Ω) {D : Finset LatticeBond} {r : ℕ}
    (hr : 1 ≤ r) (hD : D ⊆ internalBonds Ω) :
    DependsOn (fun z => Tube.weight betaChi o D z / Tube.weight betaChi o (edges D r) z)
      (region Ω (boundary r) : Set ↥Ω) := by
  have hu (z : ↥Ω → Circle) :
      Tube.weight betaChi o D z / Tube.weight betaChi o (edges D r) z =
        Tube.weight betaChi o (D \ edges D r) z := by
    apply (div_eq_iff (graphWeight_pos _ _ _ z).ne').mpr
    rw [mul_comm]
    exact (Door.weight_sdiff o (edges_subset D r) z).symm
  intro z w he
  dsimp only
  rw [hu, hu]
  exact Door.weight_depends o (Finset.sdiff_subset.trans hD) (ends hr) z w he

private theorem same_deletion {r s : ℕ} (hr : 1 ≤ r) (h : r + 2 ≤ s)
    (D : Finset LatticeBond) :
    edges D s \ edges (edges D s) r = D \ edges D r := by
  ext e
  constructor
  · intro he
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp he
    exact Finset.mem_sdiff.mpr ⟨edges_subset _ _ ht,
      fun h => hn (mem_edges.mpr ⟨ht, (mem_edges.mp h).2⟩)⟩
  · intro he
    obtain ⟨hx,hy⟩ := ends hr e he
    have hs := Critical.Cut.box_subset (show r + 1 ≤ s by omega)
    obtain ⟨hd,hn⟩ := Finset.mem_sdiff.mp he
    have ht : e ∈ edges D s := mem_edges.mpr ⟨hd,
      ⟨fun _ => hs (Finset.mem_sdiff.mp hy).1, fun _ => hs (Finset.mem_sdiff.mp hx).1⟩⟩
    exact Finset.mem_sdiff.mpr ⟨ht, fun he => hn (mem_edges.mpr ⟨hd, (mem_edges.mp he).2⟩)⟩

theorem weight_two (o : ↥Ω) {r s : ℕ} (hr : 1 ≤ r) (h : r + 2 ≤ s)
    (D : Finset LatticeBond) (z : ↥Ω → Circle) :
    Tube.weight betaChi o D z * Tube.weight betaChi o (edges (edges D s) r) z =
      Tube.weight betaChi o (edges D r) z * Tube.weight betaChi o (edges D s) z := by
  have he := Door.weight_sdiff o (edges_subset (edges D s) r) z
  rw [same_deletion hr h] at he
  rw [← Door.weight_sdiff o (edges_subset D r) z, ← he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Cut
end
