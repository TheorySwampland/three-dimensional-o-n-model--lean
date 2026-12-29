module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Collar.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reduce.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact.Interior

open Critical Metric Set Scaling
open Footprint (square)

private theorem clamp {l r x d : ℝ} (h : l ≤ r) (hd : 0 ≤ d)
    (hl : l - d ≤ x) (hr : x ≤ r + d) :
    ∃ y, y ∈ Icc l r ∧ |x-y| ≤ d := by
  rcases le_or_gt x l with hxl | hxl
  · refine ⟨l,⟨le_rfl,h⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [hl,hxl,hd]
  rcases le_or_gt r x with hrx | hrx
  · refine ⟨r,⟨h,le_rfl⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [hr,hrx,hd]
  exact ⟨x,⟨hxl.le,hrx.le⟩,by simpa using hd⟩

/-- Both sides of a closed square can be extended by a fixed positive amount
while keeping the resulting rectangle inside its open neighbourhood. -/
theorem square_margin {E : Set ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hE : IsOpen E) (hsub : square c r ⊆ E) :
    ∃ u v : ℂ, u.re ≤ v.re ∧ u.im ≤ v.im ∧ Local.rectangle u v = square c r ∧
      ∃ d > 0, Hole.Seam.inner u v d ⊆ E := by
  let u : ℂ := ⟨c.re-r,c.im-r⟩
  let v : ℂ := ⟨c.re+r,c.im+r⟩
  have h₁ : u.re ≤ v.re := by change c.re-r ≤ c.re+r; linarith only [hr]
  have h₂ : u.im ≤ v.im := by change c.im-r ≤ c.im+r; linarith only [hr]
  have heq : Local.rectangle u v = square c r := by
    ext w
    change ((c.re-r ≤ w.re ∧ w.re ≤ c.re+r) ∧ (c.im-r ≤ w.im ∧ w.im ≤ c.im+r)) ↔
      (|w.re-c.re| ≤ r ∧ |w.im-c.im| ≤ r)
    simp only [abs_le]
    constructor
    · rintro ⟨⟨a,b⟩,⟨d,e⟩⟩
      exact ⟨⟨by linarith only [a],by linarith only [b]⟩,
        ⟨by linarith only [d],by linarith only [e]⟩⟩
    · rintro ⟨⟨a,b⟩,⟨d,e⟩⟩
      exact ⟨⟨by linarith only [a],by linarith only [b]⟩,
        ⟨by linarith only [d],by linarith only [e]⟩⟩
  obtain ⟨s,hs,hE'⟩ := (Footprint.square_compact c r).exists_cthickening_subset_open hE hsub
  let d := s/4
  have hd : 0 < d := div_pos hs (by norm_num)
  refine ⟨u,v,h₁,h₂,heq,d,hd,?_⟩
  intro w hw
  change ((u.re + -(2*d) ≤ w.re ∧ w.re ≤ v.re + 2*d) ∧
    (u.im + -(2*d) ≤ w.im ∧ w.im ≤ v.im + 2*d)) at hw
  obtain ⟨y,hy,hy'⟩ := clamp h₁ (mul_nonneg zero_le_two hd.le) (by
    linarith only [hw.1.1]) hw.1.2
  obtain ⟨z,hz,hz'⟩ := clamp h₂ (mul_nonneg zero_le_two hd.le) (by
    linarith only [hw.2.1]) hw.2.2
  let a : ℂ := ⟨y,z⟩
  have ha : a ∈ square c r := heq ▸ (show a ∈ Local.rectangle u v from ⟨hy,hz⟩)
  apply hE' (mem_cthickening_of_dist_le w a s (square c r) ha ?_)
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  change |w.re-y| + |w.im-z| ≤ s
  exact (add_le_add hy' hz').trans (by dsimp [d]; linarith)

/-- A site in the enlarged rectangle reads one of the exact plane samples
of any window containing the rectangle. -/
theorem center_subset (a : Spacing) {E : Set ℂ} {u v : ℂ} {d : ℝ}
    (h : Hole.Seam.inner u v d ⊆ E) :
    Hole.Reduce.center a u v d ⊆ Equator.Plane.place '' (planePosition a ⁻¹' E) := by
  intro x hx
  obtain ⟨hx₀,hxE⟩ := Hole.Seam.Geometry.mem_plane_image.mp hx
  let y : UniqueCFT.Entropy.Sweep.Site := ![x 1,x 2]
  refine ⟨y,h (show planePosition a y ∈ Hole.Seam.inner u v d from hxE),?_⟩
  funext j
  fin_cases j <;> simp [Equator.Plane.place,y,hx₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact.Interior
end
