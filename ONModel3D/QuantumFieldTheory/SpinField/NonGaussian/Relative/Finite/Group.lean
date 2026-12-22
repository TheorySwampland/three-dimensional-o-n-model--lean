module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Local.Cell

/-! A set of marked sites may occupy only part of each small tile. Sum over the complete tiles on the response side, with no multiplicity inside their union. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open MeasureTheory Bridge Threshold
open Bridge.Prediction (observedSites mem_observedSites)
open Height.Local (mem_block corner)
open NearLeg (width width_pos)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height (tile)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site}
  {q : ↥Λ → ℝ} {Y S : Finset ↥Λ} {n : ℕ} {C ρ : ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ

def group (n : ℕ) (Y : Finset ↥Λ) (d : Site) :=
  Y.filter fun z => tile n z.val = d

theorem group_sum (n : ℕ) (Y : Finset ↥Λ) (f : ↥Λ → ℝ) :
    ∑ d ∈ Y.image (fun z => tile n z.val), ∑ z ∈ group n Y d, f z = ∑ z ∈ Y, f z :=
  Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image.mpr ⟨z,hz,rfl⟩) _

theorem group_le (n : ℕ) (Y S : Finset ↥Λ) {f : ↥Λ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ d ∈ Y.image (fun z => tile n z.val), ∑ z ∈ group n S d, f z ≤ ∑ z ∈ S, f z := by
  let D := Y.image fun z => tile n z.val
  let U := S.filter fun z => tile n z.val ∈ D
  have he (d) (hd : d ∈ D) : group n S d = group n U d := by
    ext i
    simp only [group,U,Finset.mem_filter]
    exact ⟨fun ⟨hi,h⟩ => ⟨⟨hi,h.symm ▸ hd⟩,h⟩,fun ⟨⟨hi,_⟩,h⟩ => ⟨hi,h⟩⟩
  rw [Finset.sum_congr (s₁ := D) rfl (fun d hd =>
    congrArg (fun T => ∑ z ∈ T, f z) (he d hd))]
  exact (Finset.sum_fiberwise_of_maps_to (g := fun z : ↥Λ => tile n z.val)
    (s := U) (t := D) (fun _ h => (Finset.mem_filter.mp h).2) f).le.trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hf _)

theorem group_bound (a b : ↥Λ) (hq : 0 ≤ q) (hC : 0 ≤ C)
    (hs : ∀ y ∈ Y, ∀ z : ↥Λ, tile n z.val = tile n y.val → z ∈ S)
    (h : ∀ y ∈ Y, let D := observedSites Λ (block (corner n y.val) n); Trial.markMass G q a {b} D ≤ C * ∑ z ∈ D, response G q a z) :
    Trial.markMass G q a {b} Y ≤ C * ∑ z ∈ S, response G q a z := by
  simp only [Trial.markMass,Finset.sum_singleton] at h ⊢
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (group_le n Y S (f := response G q a) (response_nonneg G q a)) hC)
  rw [← group_sum n Y,Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hd
  have he : group n S (tile n y.val) = observedSites Λ (block (corner n y.val) n) := by
    ext i
    rw [group,Finset.mem_filter,mem_observedSites,mem_block]
    exact ⟨And.right,fun h => ⟨hs _ hy i h,h⟩⟩
  rw [he]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (h y hy)
  · exact fun z hz => (mem_observedSites ..).mpr (mem_block.mpr (Finset.mem_filter.mp hz).2)
  exact fun _ _ _ => div_nonneg (pairResponse_nonneg _ hq ..) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
