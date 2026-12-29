module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Cross.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Fence

/-! Closing the six arms at their outer caps, at every coupling below the
critical one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Cross

open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Shell.Cross
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical NonGaussian Construction Construction.WallGate Filter MeasureTheory
open scoped Topology

variable {β : ℝ}

open Slide (Arm coord)

open XY.Current (internalBonds mem_internal internal_mono)

variable {n w v m : ℕ} {X H : Observable} {ε c : ℝ}

namespace Frame

variable (h : Frame n w)
include h

theorem open_bound [Coupling β] {A : ℝ} (hc : Costs β n (w-2) A)
    (o : ↥(box (4 * n))) (hf : Continuous X) (hx : DependsOn X (box (scale n) : Set Site))
    (hh : Continuous H) (hu : DependsOn H (cubeWall n : Set Site)) (hb : ∀ σ, |H σ| ≤ 1)
    (ht : ∀ Z : Observable, Continuous Z →
      DependsOn Z (unionOf (output (n/2) w) : Set Site) → (∀ σ, |Z σ| ≤ 1) →
      (∫ σ, X σ * Z σ ∂(volumeLaw β (volume (n/2) w) 0 (exterior 0)).toMeasure) ≤ ε) :
    |Delete.read β o (openGraph n w) (fun σ => X σ * H σ)| ≤ A * ε := by
  have hw := h.wide
  have hshort := h.short
  have hm : 1 ≤ w := by omega
  have hs : unionOf (output (n/2) w) ⊆ volume (n/2) w \ cap (n/2) w :=
    fun _ hy => Finset.mem_sdiff.mpr ⟨h.output_subset hy, Finset.disjoint_left.mp (cap_clear hm) hy⟩
  have hsub : box (scale n) ⊆ interior (n/2) w := by
    have hu := h.center
    exact Finset.subset_inter (box_volume (by omega)) (Cut.box_subset (by omega))
  exact Fence.estimate h.extension o (interior_clear hm) hs (interior_separates hm)
    (interior_neighbors hm) hc.positive (cap_cost h hc (by omega)) hf
    (hx.mono (Finset.coe_subset.mpr hsub)) hh hu hb
    (Finset.sdiff_subset.trans (Cut.box_subset (by omega)))
    (Finset.sdiff_disjoint.mono_right (Finset.inter_subset_right.trans
      (Cut.box_subset (by omega)))) ht

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Cross
end
