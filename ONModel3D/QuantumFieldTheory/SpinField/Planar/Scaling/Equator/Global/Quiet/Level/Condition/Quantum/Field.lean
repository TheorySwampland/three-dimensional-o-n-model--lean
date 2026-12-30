module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Quantum.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Quantum.Reading
import Mathlib.Tactic.Linarith

/-! Two collars in a positive field. It remains to control the true
angle information between the collars and the entropy of a region
after every other site up to the collar width has been measured. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Quantum

open MeasureTheory Finset StatisticalMechanics
open UniqueCFT.Entropy.Partition (info)
open Equator.Plane (data place layer)
open Equator.Prior (flat)
open Turn (ensemble tilted ensemble_fits)

/-- The angle record for a field, with the digit limit taken in
the fixed time-symmetric cube. -/
def record {n : ℕ} (f : ↥(box n) → ℝ) := Plane.profile (data (ensemble (tilted f))) (layer n)

variable {n : ℕ} {Z P Q : Finset UniqueCFT.Entropy.Sweep.Site} {w K e E : ℝ}

theorem layer_bound (f : ↥(box n) → ℝ) (hw : 0 < w)
    (hz : Z ⊆ layer n) (hp : P ⊆ layer n \ Z) (hq : Q ⊆ layer n \ Z)
    (hk : ∀ i ∈ P, ‖place i‖ ≤ K)
    (hg : ∀ i ∈ P, ∀ j ∈ Q, 4*w ≤ dist (place i) (place j))
    (hc : ∀ C D, C ⊆ layer n \ Z → D ⊆ layer n \ Z →
      (∀ i ∈ C, ‖place i‖ ≤ K + 2*w) →
      (∀ i ∈ C, ∀ j ∈ D, w ≤ dist (place i) (place j)) →
      Equator.Prior.cmi (ensemble (tilted f)) (flat Z) (flat C) (flat D) ≤ e)
    (hs : ∀ M ⊆ layer n, ∀ X ⊆ layer n \ M, (∀ i ∈ X, ‖place i‖ ≤ K + 2*w) →
      (∀ i ∈ X, ∀ j ∈ layer n \ (M ∪ X), w ≤ dist (place i) (place j)) →
      record f M X ≤ E) :
    info (record f) Z P Q ≤ e + 3*E := by
  classical
  let U := layer n \ Z
  let G (r : ℝ) := U.filter fun i => ∃ j ∈ P, dist (place j) (place i) ≤ r
  let C := G w \ P
  let W := G (2*w)
  let D := G (3*w) \ W
  have hU (r) : G r ⊆ U := filter_subset _ _
  have hw' : W ⊆ U := hU _
  have hpw : P ⊆ W := fun i hi => mem_filter.mpr ⟨hp hi,i,hi,by simp [hw.le]⟩
  have hcw : C ⊆ W := by
    intro i hi
    obtain ⟨hu,j,hj,h⟩ := mem_filter.mp (mem_sdiff.mp hi).1
    exact mem_filter.mpr ⟨hu,j,hj,by linarith⟩
  have hdu : D ⊆ U := sdiff_subset.trans (hU _)
  have far {r : ℝ} (hr : r < 4*w) : Disjoint (G r) Q := by
    refine disjoint_left.mpr fun i hi hq => ?_
    obtain ⟨_,j,hj,h⟩ := mem_filter.mp hi
    exact (hg j hj i hq).not_gt (h.trans_lt hr)
  have hb : ∀ i ∈ W, ‖place i‖ ≤ K + 2*w := by
    intro i hi
    obtain ⟨_,j,hj,h⟩ := mem_filter.mp hi
    rw [dist_comm,dist_eq_norm] at h
    linarith only [h,hk j hj,norm_sub_norm_le (place i) (place j)]
  have ht := two_readings (converges f (layer n))
    (fun _ _ => Equator.Prior.Square.fits_fine (ensemble_fits _ _))
    hz hw' hdu hq hpw hcw disjoint_sdiff disjoint_sdiff (far (by linarith))
    ((far (show 3*w < 4*w by linarith)).mono_left sdiff_subset)
  have h₁ := hc C D (hcw.trans hw') hdu (fun i hi => hb i (hcw hi)) fun i hi j hj => by
    obtain ⟨_,k,hk,h⟩ := mem_filter.mp (mem_sdiff.mp hi).1
    refine le_of_not_gt fun h' => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨hdu hj,k,hk,?_⟩)
    linarith only [h,h',dist_triangle (place k) (place i) (place j)]
  have hPc : P ⊆ layer n \ (Z ∪ C) := by unfold C; grind
  have hWd : W ⊆ layer n \ (Z ∪ D) := by unfold D; grind
  have h₂ := hs (Z ∪ C) (union_subset hz ((hcw.trans hw').trans sdiff_subset))
    P hPc (fun i hi => hb i (hpw hi)) fun i hi j hj => by
    obtain ⟨hj,h⟩ := mem_sdiff.mp hj
    refine le_of_not_gt fun he => h (mem_union_left _ (mem_union_right _ ?_))
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hj,fun hz => h (mem_union_left _
      (mem_union_left _ hz))⟩,i,hi,he.le⟩,fun hp => h (mem_union_right _ hp)⟩
  have h₃ := hs (Z ∪ D) (union_subset hz (hdu.trans sdiff_subset)) W hWd hb fun i hi j hj => by
    obtain ⟨hj,h⟩ := mem_sdiff.mp hj
    obtain ⟨_,k,hk,hd⟩ := mem_filter.mp hi
    refine le_of_not_gt fun he => h (mem_union_left _ (mem_union_right _ ?_))
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hj,fun hz => h (mem_union_left _
      (mem_union_left _ hz))⟩,k,hk,?_⟩,fun hm => h (mem_union_right _ hm)⟩
    linarith only [hd,he,dist_triangle (place k) (place i) (place j)]
  unfold record at *
  linarith only [ht,h₁,h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Quantum
end
