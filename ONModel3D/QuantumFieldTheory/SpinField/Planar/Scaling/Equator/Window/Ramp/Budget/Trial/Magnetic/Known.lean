module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Increment
import Mathlib.Tactic.Ring

/-! # Private readings over a known set of true angles

Subtracting each letter's conditional entropy makes a reading free
once all the spins in its window are known. This remains valid in
the presence of other Gaussian and magnetic records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open UniqueCFT.Entropy

variable {ν : Channel.State} {U : Finset Site} {F G : Finset Entry} {i : Entry}

theorem known_on (hν : ResamplesWindow betaChi U ν) (X : ℝ)
    (hf : Inside U F) (hs : support i ⊆ F.toLeft.toLeft) :
    H ν X (insert i F) = H ν X F := by
  by_cases hi : i ∈ F
  · rw [insert_eq_of_mem hi]
  let A := (insert i F).toRight
  have hA : F.toRight ⊆ A := sub_right (subset_insert i F)
  have hi' : Inside U (insert i F) := by
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hs.trans hf.truth
    exact hf j hj
  have hu : ∀ j : Tag, i = .inr j → j ∈ A := by
    rintro j h
    exact mem_toRight.mpr (by rw [← h]; exact mem_insert_self _ _)
  rw [H_eq X hν hi' (Subset.refl A),H_eq X hν hf hA,sum_insert hi]
  simp only [score_insert ν X U hi hs]
  rw [integral_add (score_integrable ..) (fee_integrable ..),fee_charge ν X hu]
  ring

theorem known (hν : ResamplesWindow betaChi U ν) (X : ℝ)
    (hs : support i ⊆ F.toLeft.toLeft) :
    localH ν X U (insert i F) = localH ν X U F := by
  unfold localH restrict
  rw [filter_insert]
  split
  · rename_i h
    refine known_on hν X (inside_restrict U F) ?_
    intro x hx
    exact mem_toLeft.mpr (mem_toLeft.mpr (mem_filter.mpr
      ⟨mem_toLeft.mp (mem_toLeft.mp (hs hx)),singleton_subset_iff.mpr (h hx)⟩))
  rfl

theorem generate (hν : ResamplesWindow betaChi U ν) (X : ℝ)
    (h : ∀ i ∈ G, support i ⊆ F.toLeft.toLeft) :
    localH ν X U (F ∪ G) = localH ν X U F := by
  induction G using Finset.induction_on with
  | empty => simp
  | @insert i G hi ih =>
    rw [union_insert,known hν X (F := F ∪ G) (i := i) (fun x hx =>
      mem_toLeft.mpr (mem_toLeft.mpr (mem_union_left _
        (mem_toLeft.mp (mem_toLeft.mp (h i (mem_insert_self _ _) hx))))))]
    exact ih fun j hj => h j (mem_insert_of_mem hj)

theorem private_channels (hν : ResamplesWindow betaChi U ν) (X : ℝ) (P : Finset Entry)
    (h : ∀ i ∈ G, support i ⊆ F.toLeft.toLeft) :
    cmi (localH ν X U) P F G = 0 := by
  have ht : ∀ i ∈ G, support i ⊆ (P ∪ F).toLeft.toLeft :=
    fun i hi _ hx => mem_toLeft.mpr (mem_toLeft.mpr
      (mem_union_right _ (mem_toLeft.mp (mem_toLeft.mp (h i hi hx)))))
  rw [cmi,generate hν X h,generate hν X ht]
  ring

theorem H_fresh (hν : ResamplesWindow betaChi U ν) (X : ℝ) (hf : Inside U F)
    {A : Finset Tag} (h : ∀ j ∈ A, old (truth j.2.1) ⊆ F) :
    H ν X (F ∪ fresh A) = H ν X F := by
  have hs : ∀ i ∈ fresh A, support i ⊆ F.toLeft.toLeft := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact fun x hx => mem_toLeft.mpr (mem_toLeft.mpr
      (h j hj (mem_old.mpr ((mem_truth x _).mpr hx))))
  have ha : Inside U (fresh A) := fun i hi => (hs i hi).trans hf.truth
  rw [← localH_eq ν X (hf.union ha),← localH_eq ν X hf]
  exact generate hν X hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
