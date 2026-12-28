module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Coordinate

/-! Read the ordinary and once-wired response sums using the
physical site tests in the two endpoint comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical Filter NonGaussian.Bridge Arrival

variable {β : ℝ} {s N : ℕ}

theorem ordinary_test (i : ↥(box N)) (hi : i ∈ right s N) :
    ∃ z ∈ box (3*s), place N (Wire.center s) z = i := by
  refine ⟨i.val - Wire.center s, Cut.box_subset (show s ≤ 3*s by omega)
    (mem_right.mp hi),Subtype.ext ?_⟩
  have h : Wire.center s + (i.val - Wire.center s) = i.val := by abel
  rw [place,dite_eq_left (show Wire.center s + (i.val - Wire.center s) ∈ box N by
    rw [h]; exact i.property)]
  exact h

theorem merged_test (i : Option ↥(box N)) (hi : i ∈ (left s N).image some) :
    ∃ z ∈ box (10*s), sample N z = i := by
  obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hi
  refine ⟨i.val,Cut.box_subset (show s ≤ 10*s by omega) (mem_left.mp hi'),
    congrArg some (Subtype.ext ?_)⟩
  rw [place,dite_eq_left (show 0 + i.val ∈ box N by simp)]
  exact zero_add _

theorem ordinary_read (hb : 0 ≤ β)
    (hN : ∀ z ∈ box (3*s), Wire.center s + z ∈ box N)
    (x : ↥(box N)) :
    (∑ y ∈ box (3*s), response (freeGraph hb (box N)) 1 x (place N (Wire.center s) y)) =
      ∑ y ∈ box (3*s), freeResponse hb (box N) x.val (Wire.center s + y) := by
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [freeResponse,dite_eq_left ⟨x.property,hN y hy⟩,place,dite_eq_left (hN y hy)]

theorem merged_read (hb : 0 ≤ β) (hs : 1 ≤ s) (hN : box (10*s) ⊆ box N) :
    (∑ y ∈ box (10*s), response (mergedGraph hb s N) 1 none (sample N y)) =
      ∑ y ∈ box (10*s), Wire.oneEnd hb s N y := by
  refine Finset.sum_congr rfl fun y hy => ?_
  have hx : 0 + y ∈ box N := by rw [zero_add]; exact hN hy
  have he : place N 0 y = ⟨y,hN hy⟩ := by
    rw [place,dite_eq_left hx]
    exact Subtype.ext (zero_add _)
  rw [Wire.oneEnd,dite_eq_left (hN hy),right_some hs (i := ⟨y,hN hy⟩) hy, response_comm]
  simp only [sample,Function.comp_apply,he]
  rfl

theorem room (s : ℕ) :
    ∀ᶠ N in atTop, box (10*s) ⊆ box N ∧ ∀ z ∈ box (3*s), Wire.center s+z ∈ box N := by
  filter_upwards [StatisticalMechanics.eventually_subset_box (box (10*s)),
    StatisticalMechanics.eventually_subset_box ((box (3*s)).image (Wire.center s + ·))]
    with N h₁ h₂
  exact ⟨h₁,fun z hz => h₂ (Finset.mem_image_of_mem _ hz)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
