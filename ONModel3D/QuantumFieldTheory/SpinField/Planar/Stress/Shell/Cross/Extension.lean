module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Fence

/-!
# Closing the six arms at their outer caps
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical NonGaussian Construction Construction.WallGate Filter MeasureTheory
open scoped Topology

namespace Cross

open Slide (Arm coord)

open XY.Current (internalBonds mem_internal internal_mono)

variable {n w v m : ℕ} {X H : Observable} {ε c : ℝ}

namespace Frame

variable (h : Frame n w)
include h

theorem extension :
    Fence.Extension (box (4 * n)) (volume (n/2) w) (cap (n/2) w) (openGraph n w) := by
  have hΩ := h.ambient.trans (Cut.box_subset (show n ≤ 4*n by omega))
  have ht : cap (n/2) w ⊆ volume (n/2) w := cap_subset (by have := h.wide; omega)
  refine ⟨hΩ, ht, Finset.sdiff_subset, ?_, ?_⟩
  · intro e he
    exact Finset.mem_sdiff.mpr ⟨internal_mono hΩ he, fun h' =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h').1).2 he⟩
  · intro e he hu
    by_contra hn
    apply (Finset.mem_sdiff.mp he).2
    have hm : e ∈ incidentBonds (volume (n/2) w) :=
      mem_incident.mpr (hu.imp (fun h => (Finset.mem_sdiff.mp h).1)
        (fun h => (Finset.mem_sdiff.mp h).1))
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hm, hn⟩, fun hc => ?_⟩
    rw [mem_incident] at hc
    simp only [Finset.mem_sdiff] at hu
    rw [mem_internal] at hn
    rcases hu with hx | hy <;> rcases hc with ha | hb
    · exact hx.2 ha
    · exact hn ⟨hx.1, ht hb⟩
    · exact hn ⟨ht ha, hy.1⟩
    · exact hy.2 hb

theorem open_bound {A : ℝ} (hc : Costs n (w-2) A)
    (o : ↥(box (4 * n))) (hf : Continuous X) (hx : DependsOn X (box (scale n) : Set Site))
    (hh : Continuous H) (hu : DependsOn H (cubeWall n : Set Site)) (hb : ∀ σ, |H σ| ≤ 1)
    (ht : ∀ Z : Observable, Continuous Z →
      DependsOn Z (unionOf (output (n/2) w) : Set Site) → (∀ σ, |Z σ| ≤ 1) →
      (∫ σ, X σ * Z σ ∂(volumeLaw betaChi (volume (n/2) w) 0 (exterior 0)).toMeasure) ≤ ε) :
    |Delete.read o (openGraph n w) (fun σ => X σ * H σ)| ≤ A * ε := by
  have hw := h.wide
  have hshort := h.short
  have hm : 1 ≤ w := by omega
  have hs : unionOf (output (n/2) w) ⊆ volume (n/2) w \ cap (n/2) w :=
    fun _ hy => Finset.mem_sdiff.mpr ⟨h.output_subset hy, Finset.disjoint_left.mp (cap_clear hm) hy⟩
  have hsub : box (scale n) ⊆ interior (n/2) w := by
    have hu := h.center
    exact Finset.subset_inter (box_volume (by omega)) (Cut.box_subset (by omega))
  exact h.extension.estimate o (interior_clear hm) hs (interior_separates hm)
    (interior_neighbors hm) hc.positive (cap_cost h hc (by omega)) hf
    (hx.mono (Finset.coe_subset.mpr hsub)) hh hu hb
    (Finset.sdiff_subset.trans (Cut.box_subset (by omega)))
    (Finset.sdiff_disjoint.mono_right (Finset.inter_subset_right.trans
      (Cut.box_subset (by omega)))) ht

end Frame

end Cross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
