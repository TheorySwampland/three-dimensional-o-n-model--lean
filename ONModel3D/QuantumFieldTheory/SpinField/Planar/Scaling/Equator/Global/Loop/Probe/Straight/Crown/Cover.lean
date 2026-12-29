module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Place

/-! A pair of local nets separates the two regions with fourfold
clearance. The occupied cells are fixed before the finite volume
in the plane is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown

open UniqueCFT.Entropy.Half Finset

variable {n : ℕ} {P Q : Set ℂ}

theorem Localized.cover (h : Localized n P Q) (hn : 1 ≤ n)
    {ι : Type*} (p : ι → ℂ) (A : Finset ι) (ha : ∀ i ∈ A, p i ∈ P) :
    ∃ J : Finset Disk, (J.card : ℝ) ≤ 2 * count n ∧
      (∀ z ∈ J, 0 < z.2 ∧ ∀ w ∈ Q, 4*z.2 ≤ ‖w - z.1‖) ∧
      ∀ i ∈ A, ∃ z ∈ J, ‖p i - z.1‖ ≤ z.2 := by
  classical
  obtain ⟨r,hr,c,hpos,hsep⟩ := h
  let E (j : Bool) := A.filter fun i => ‖p i - c j‖ ≤ 2*span n r
  choose J hc hz hi using fun j =>
    cover_one hn hr p (E j) (c j) (fun _ hh => (mem_filter.mp hh).2)
  refine ⟨univ.biUnion J,?_,?_,?_⟩
  · have hb := (Nat.cast_le (α := ℝ)).mpr (card_biUnion_le (s := univ) (t := J))
    rw [Nat.cast_sum] at hb
    refine hb.trans ((sum_le_sum fun i _ => hc i).trans_eq ?_)
    simp
  · intro z hu
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
    obtain ⟨hd,i,hei,he⟩ := hz j z hj
    refine ⟨hd.symm ▸ (by positivity : 0 < r / 5),?_⟩
    intro w hw
    have hs := hsep _ (ha i (mem_filter.mp hei).1) w hw
    have ht := dist_triangle_right (p i) w z.1
    simp only [dist_eq_norm] at ht hs
    linarith only [hd,he,hs,ht]
  · intro i hu
    obtain ⟨j,hj⟩ := hpos _ (ha i hu)
    obtain ⟨z,hz,he⟩ := hi j i (mem_filter.mpr ⟨hu,hj⟩)
    exact ⟨z,mem_biUnion.mpr ⟨j,mem_univ _,hz⟩,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown
end
