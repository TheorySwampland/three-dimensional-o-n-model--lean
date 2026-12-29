module

public import UniqueCFT.Entropy.Inner.Polygon.Corridor
import Mathlib.Tactic.Linarith

/-! Compare two horizontal increments by filling the left and right
parts of each row in succession. The intermediate window is obtained
by extending the smaller window across the width of the larger one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon

variable {S : Finset Sweep.Site → ℝ} {n : ℕ} {M q r u D : ℝ} {A B C : Set ℂ}

private theorem right_union (hc : C ⊆ A) (ha : Convex ℝ A) (hu : 0 ≤ u)
    (hd : A ⊆ extend C (-D) 0) :
    extend C 0 u ∪ A = extend A 0 u := by
  refine Subset.antisymm (union_subset (extend_subset hc _ _) (subset_extend le_rfl hu _)) ?_
  rintro z ⟨s,hs,hz⟩
  obtain ⟨t,ht,hw⟩ := hd hz
  rw [sub_sub, ← Complex.ofReal_add] at hw
  rcases le_total 0 (s+t) with he | he
  · exact Or.inl ⟨s+t,⟨he,by linarith only [hs.2,ht.2]⟩,hw⟩
  right
  have hh : z-(↑(0:ℝ) : ℂ) ∈ A :=
    (section_convex ha z).ordConnected.out (hc hw) hz ⟨he,hs.1⟩
  simpa using hh

private theorem left_union (ha : A ⊆ B) (hb : Convex ℝ B) (hu : 0 ≤ u)
    (hd : B ⊆ extend A 0 D) :
    extend A (-u) 0 ∪ B = extend B (-u) 0 := by
  refine Subset.antisymm (union_subset (extend_subset ha _ _)
    (subset_extend (neg_nonpos.mpr hu) le_rfl _)) ?_
  rintro z ⟨s,hs,hz⟩
  obtain ⟨t,ht,hw⟩ := hd hz
  rw [sub_sub, ← Complex.ofReal_add] at hw
  rcases le_total (s+t) 0 with he | he
  · exact Or.inl ⟨s+t,⟨by linarith only [hs.1,ht.1],he⟩,hw⟩
  right
  have hh : z-(↑(0:ℝ) : ℂ) ∈ B :=
    (section_convex hb z).ordConnected.out hz (ha hw) ⟨hs.2,he⟩
  simpa using hh

private theorem two_shifts (hs : StripEntropy S M) (hu : 0 ≤ u) (hd : 0 ≤ D)
    (hw : Window C) (ho : IsOpen C) (hc : Convex ℝ C)
    (hw' : Window B) (ho' : IsOpen B) (hc' : Convex ℝ B)
    (hi : C ⊆ B) (cover : B ⊆ extend C (-D) 0 ∪ extend C 0 D) :
    elongated S B u - elongated S B 0 ≤ elongated S C u - elongated S C 0 := by
  let A := B ∩ extend C (-D) 0
  have ha : C ⊆ A := subset_inter hi (subset_extend (neg_nonpos.mpr hd) le_rfl _)
  have hb : A ⊆ B := inter_subset_left
  have hm : Convex ℝ A := hc'.inter (extend_convex hc _ _)
  have hi' : B ⊆ extend A 0 D := by
    intro z hz
    rcases cover hz with h|h
    · exact subset_extend le_rfl hd A ⟨hz,h⟩
    exact extend_subset ha _ _ h
  have he : extend C 0 u ∩ A = C := by
    refine Subset.antisymm ?_ (subset_inter (subset_extend le_rfl hu _) ha)
    exact (inter_subset_inter_right _ (show A ⊆ extend C (-D) 0 from inter_subset_right)).trans_eq
      (by rw [inter_comm,extend_inter hc (neg_nonpos.mpr hd) le_rfl hu,extend_zero])
  have hf : extend A (-u) 0 ∩ B = A := by
    refine Subset.antisymm ?_ (subset_inter (subset_extend (neg_nonpos.mpr hu) le_rfl _) hb)
    exact (inter_subset_inter_right _ hi').trans_eq
      (by rw [extend_inter hm (neg_nonpos.mpr hu) le_rfl hd,extend_zero])
  have hA : Window A := hw'.inter (window_extend hw ho _ _)
  have hO : IsOpen A := ho'.inter (extend_open ho _ _)
  have h₁ := average_submodular hs.submod (window_extend hw ho 0 u) hA
  have h₂ := average_submodular hs.submod (window_extend hA hO (-u) 0) hw'
  rw [he,right_union ha hm hu inter_subset_right] at h₁
  rw [hf,left_union hb hc' hu hi',average_extend hs.translate hw' ho',
    average_extend hs.translate hA hO,zero_sub,neg_neg] at h₂
  rw [elongated_zero,elongated_zero]
  unfold elongated at h₂ ⊢
  linarith only [h₁,h₂]

theorem same_height (hs : StripEntropy S M) (hu : 0 ≤ u)
    (hw : Window C) (ho : IsOpen C) (hc : Convex ℝ C)
    (hw' : Window B) (ho' : IsOpen B) (hc' : Convex ℝ B)
    (hi : C ⊆ B) (hh : Complex.im '' B ⊆ Complex.im '' C) :
    elongated S B u - elongated S B 0 ≤ elongated S C u - elongated S C 0 := by
  obtain ⟨D,hD⟩ := isBounded_iff_forall_norm_le.mp hw'.bounded
  apply two_shifts hs hu (D := 2*|D|) (by positivity) hw ho hc hw' ho' hc' hi
  intro z hz
  obtain ⟨w,hw,he⟩ := hh (mem_image_of_mem Complex.im hz)
  have hb (x : ℂ) (hx : x ∈ B) : |x.re| ≤ |D| := (Complex.abs_re_le_norm x).trans
    ((hD _ hx).trans (le_abs_self _))
  have hd := (abs_sub _ _).trans (add_le_add (hb z hz) (hb w (hi hw)))
  have heq : z - ((z.re-w.re : ℝ):ℂ) = w := by
    apply Complex.ext <;> simp [he]
  rcases le_total (z.re-w.re) 0 with ht|ht
  · exact Or.inl ⟨_,⟨by linarith only [(abs_le.mp hd).1],ht⟩,by rwa [heq]⟩
  exact Or.inr ⟨_,⟨ht,by linarith only [(abs_le.mp hd).2]⟩,by rwa [heq]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
