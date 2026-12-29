module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Placement.Region
import Mathlib.Tactic.Linarith

/-! Rectangular shells with different widths on the two sides.
Either width may vanish. Positive total width leaves the two closed
parts of the complement disjoint. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary

open QFTInfra.Foundation
open Block.Placement (inside outside inside_open outside_open)

def insideAt (u v : Point 2) (r : ℝ) :=
  inside (fun j => u j + r) (fun j => v j - r)

def outsideAt (u v : Point 2) (s : ℝ) :=
  outside (fun j => u j - s) (fun j => v j + s)

def band (u v : Point 2) (r s : ℝ) :=
  insideAt u v (-s) ∩ outsideAt u v (-r)

variable {u v : Point 2} {r s r' s' : ℝ}

theorem insideAt_zero (u v : Point 2) : insideAt u v 0 = inside u v := by
  simp only [insideAt,add_zero,sub_zero]

theorem outsideAt_zero (u v : Point 2) : outsideAt u v 0 = outside u v := by
  simp only [outsideAt,add_zero,sub_zero]

theorem insideAt_anti (u v : Point 2) : Antitone (insideAt u v) := by
  intro r s h x hx j
  exact ⟨lt_of_le_of_lt (add_le_add_right h _) (hx j).1,
    lt_of_lt_of_le (hx j).2 (sub_le_sub_left h _)⟩

theorem outsideAt_anti (u v : Point 2) : Antitone (outsideAt u v) := by
  rintro r s h x ⟨j,hj⟩
  exact ⟨j,hj.imp (fun hl => lt_of_lt_of_le hl (sub_le_sub_left h _))
    (fun hg => lt_of_le_of_lt (add_le_add_right h _) hg)⟩

theorem band_mono (hr : r ≤ r') (hs : s ≤ s') : band u v r s ⊆ band u v r' s' :=
  Set.inter_subset_inter (insideAt_anti _ _ (neg_le_neg hs))
    (outsideAt_anti _ _ (neg_le_neg hr))

theorem band_inside (hr : 0 ≤ r) : band u v r 0 = band u v r r ∩ inside u v := by
  refine Set.Subset.antisymm (fun x hx => ⟨band_mono le_rfl hr hx,?_⟩) ?_
  · simpa only [neg_zero,insideAt_zero] using hx.1
  rintro x ⟨hx,hx'⟩
  exact ⟨by simpa only [neg_zero,insideAt_zero] using hx',hx.2⟩

theorem band_outside (hs : 0 ≤ s) : band u v 0 s = band u v s s ∩ outside u v := by
  refine Set.Subset.antisymm (fun x hx => ⟨band_mono hs le_rfl hx,?_⟩) ?_
  · simpa only [neg_zero,outsideAt_zero] using hx.2
  rintro x ⟨hx,hx'⟩
  exact ⟨hx.1,by simpa only [neg_zero,outsideAt_zero] using hx'⟩

theorem insideAt_open (u v : Point 2) (r : ℝ) : IsOpen (insideAt u v r) :=
  inside_open.preimage (continuous_id.prodMk
    (continuous_const (y := ((fun j => u j + r),(fun j => v j - r)))))

theorem outsideAt_open (u v : Point 2) (s : ℝ) : IsOpen (outsideAt u v s) :=
  outside_open.preimage (continuous_id.prodMk
    (continuous_const (y := ((fun j => u j - s),(fun j => v j + s)))))

theorem band_compl (u v : Point 2) (r s : ℝ) :
    (band u v r s)ᶜ = (outsideAt u v (-r))ᶜ ∪ (insideAt u v (-s))ᶜ := by
  rw [band,Set.compl_inter,Set.union_comm]

theorem sides_disjoint (h : 0 < r + s) :
    Disjoint (outsideAt u v (-r))ᶜ (insideAt u v (-s))ᶜ := by
  refine Set.disjoint_left.mpr fun x hx hy => hy ?_
  intro j
  have hl : u j - -r ≤ x j := le_of_not_gt fun hg => hx ⟨j,.inl hg⟩
  have hr : x j ≤ v j + -r := le_of_not_gt fun hg => hx ⟨j,.inr hg⟩
  exact ⟨by linarith only [h,hl],by linarith only [h,hr]⟩

theorem insideAt_subset (u v : Point 2) (r : ℝ) :
    insideAt u v r ⊆ (outsideAt u v (-r))ᶜ := by
  rintro x hx ⟨j,hj|hj⟩
  · linarith only [hj,(hx j).1]
  linarith only [hj,(hx j).2]

theorem outsideAt_subset (u v : Point 2) (s : ℝ) :
    outsideAt u v s ⊆ (insideAt u v (-s))ᶜ := by
  rintro x ⟨j,hj|hj⟩ hx
  · linarith only [hj,(hx j).1]
  linarith only [hj,(hx j).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary
