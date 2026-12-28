module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Delete.Read

/-!
# The cost of passing from a partial to a complete cut

Only the root portions of the side walls are still connected to the
ambient box. Once they are removed, the complete central component is
integrated under its own free law.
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

/-- The ambient graph after deleting the separated groups. -/
def grouped (m n w v : ℕ) :=
  internalBonds (box m) \ Finset.univ.biUnion (group (n / 2) w v)

/-- The original free box with the side walls removed. -/
def openGraph (n w : ℕ) :=
  internalBonds (box (4*n)) \ sides (n/2) w

theorem interior_covered (h : Frame n w) (hm : n ≤ m) {J : Finset LatticeBond}
    (hj : J ⊆ Delete.cut (volume (n/2) w)) :
    internalBonds (box (16 * scale n)) ⊆ internalBonds (box m) \ J := by
  intro z hz
  have hi := internal_mono h.core_subset hz
  exact Finset.mem_sdiff.mpr ⟨internal_mono (h.ambient.trans (Cut.box_subset hm)) hi,
    fun hh => (Finset.mem_sdiff.mp (hj hh)).2 hi⟩

theorem root_estimate (h : Frame n w) (hm : n ≤ m) (o : ↥(box m))
    (hv : 1 ≤ v) (hv' : 16 * v ≤ w) (hnw : c * n ≤ 2 * w)
    (he : Delete.Estimates n v 108 c ε) (hf : Continuous X)
    (hx : DependsOn X (box (scale n) : Set Site)) (hh : Continuous H)
    (hu : DependsOn H (unionOf (output (n/2) w) : Set Site)) (hb : ∀ σ, |H σ| ≤ 1) :
    |Delete.read o (grouped m n w v) (fun σ => X σ * H σ) -
      ∫ σ, X σ * H σ ∂(volumeLaw betaChi (volume (n/2) w) 0 (exterior 0)).toMeasure| ≤
        ε * ∫ σ, |X σ| ∂(freeCube (scale n)).toMeasure := by
  have hΩ := h.ambient.trans (Cut.box_subset hm)
  have hi : box (scale n) ⊆ volume (n/2) w :=
    (Cut.box_subset (show scale n ≤ 16 * scale n by omega)).trans h.core_subset
  have hd : DependsOn (fun σ => X σ * H σ) (volume (n/2) w : Set Site) :=
    fun ⦃_ _⦄ heq => congrArg₂ (· * ·) (hx (fun _ hp => heq _ (hi hp)))
      (hu (fun _ hp => heq _ (h.output_subset hp)))
  rw [← Delete.read_cut o hΩ (hf.fun_mul hh) hd]
  refine he h.base _ o _ _ _ _ _ (h.root_scale hv hv' hnw) h.outside_core
    (h.core_subset.trans hΩ) (h.output_subset.trans hΩ) Finset.sdiff_subset
    (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) group_subset)
    (interior_covered h hm (Finset.Subset.refl _)) ?_ hf hx hh hu hb
  intro z hz
  obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp hz
  have h' := Finset.mem_sdiff.mp ha
  exact remainder_supported hv (by omega)
    (by_contra fun hn => hb (Finset.mem_sdiff.mpr ⟨h'.1, hn⟩)) h'.2

theorem side_estimate (h : Frame n w) (o : ↥(box (4 * n)))
    (he : Delete.Estimates n w 108 (1/4) ε)
    (hf : Continuous X) (hx : DependsOn X (box (scale n) : Set Site)) (hh : Continuous H)
    (hu : DependsOn H (cubeWall n : Set Site)) (hb : ∀ σ, |H σ| ≤ 1) :
    |(∫ σ, X σ * H σ ∂(freeCube n).toMeasure) -
      Delete.read o (openGraph n w) (fun σ => X σ * H σ)| ≤
        ε * ∫ σ, |X σ| ∂(freeCube (scale n)).toMeasure := by
  have hm : n ≤ 4 * n := by omega
  have hi : box (scale n) ⊆ box (4 * n) := Cut.box_subset (by unfold scale; omega)
  have hj : cubeWall n ⊆ box (4 * n) := Finset.sdiff_subset.trans (Cut.box_subset hm)
  have hd : DependsOn (fun σ => X σ * H σ) (box (4 * n) : Set Site) :=
    fun ⦃_ _⦄ heq => congrArg₂ (· * ·) (hx (fun _ hp => heq _ (hi hp)))
      (hu (fun _ hp => heq _ (hj hp)))
  rw [freeCube, ← Delete.read_full o (hf.fun_mul hh) hd]
  refine he h.base _ o _ _ _ _ _ h.side_scale h.wall_outside
    (h.core_subset.trans (h.ambient.trans (Cut.box_subset hm))) hj (Finset.Subset.refl _)
    Finset.sdiff_subset (interior_covered h hm Finset.sdiff_subset) ?_ hf hx hh hu hb
  intro z hz
  obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hz
  exact sides_supported (by have := h.wide; omega)
    (by_contra fun hn => h₂ (Finset.mem_sdiff.mpr ⟨h₁, hn⟩))

end Cross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
