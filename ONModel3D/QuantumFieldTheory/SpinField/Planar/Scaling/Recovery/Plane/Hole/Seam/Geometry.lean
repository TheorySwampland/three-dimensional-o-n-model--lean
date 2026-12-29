module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Seam.Geometry.Definition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Distances for the strip interiors and the endpoint pieces. The
estimates use the actual lattice norm at the specified physical spacing. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Seam.Geometry

open Critical Set
open Scaling.Equator.Prior.Square (coordinate_norm)

variable {a : Spacing} {u v : ℂ} {δ M w d : ℝ} {x y : Site} {b c : Fin 2} {e : Fin 4}

private theorem coordinate_distance (k : Fin 3) :
    |location a x k-location a y k| ≤ a.val*‖x-y‖ := by
  have h := coordinate_norm (x-y) k
  rw [Pi.sub_apply, Int.cast_sub] at h
  change |a.val * (x k : ℝ)-a.val * (y k : ℝ)| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos a.property]
  exact mul_le_mul_of_nonneg_left h a.property.le

private theorem across_edge {l r c d : ℝ}
    (h : (r ≤ c ∧ c ≤ l) ∨ (l ≤ c ∧ c ≤ r)) (hd : d ≤ |l-c|) : d ≤ |l-r| := by
  rcases h with ⟨hr,hl⟩ | ⟨hl,hr⟩
  · have hclear : d ≤ l-c := by simpa only [abs_of_nonneg (sub_nonneg.mpr hl)] using hd
    exact (hclear.trans (by linarith only [hr])).trans (le_abs_self (l-r))
  · have hclear : d ≤ -(l-c) := by simpa only [abs_of_nonpos (sub_nonpos.mpr hl)] using hd
    exact (hclear.trans (by linarith only [hr])).trans (neg_le_abs (l-r))

private theorem height_bounds (huv : u.im ≤ v.im) (hδ : 0 ≤ δ) (b : Fin 2) :
    u.im-δ ≤ height u v δ b ∧ height u v δ b ≤ v.im+δ := by
  have h : u.im-δ ≤ v.im+δ := by linarith only [huv,hδ]
  fin_cases b
  · exact ⟨le_rfl,h⟩
  · exact ⟨h,le_rfl⟩

private theorem inner_iff :
    Complex.mk (location a x 1) (location a x 2) ∈ inner u v δ ↔
      (u.re-2*δ ≤ location a x 1 ∧ location a x 1 ≤ v.re+2*δ) ∧
      (u.im-2*δ ≤ location a x 2 ∧ location a x 2 ≤ v.im+2*δ) := by
  simp [inner, Local.rectangle, Rectangle.shift, sub_eq_add_neg]

/-- A strip interior is separated from every site in the inner and
far records. The outer frame has the indicated vertical margins. -/
theorem subject_base (huv : u.im ≤ v.im) (hd : 0 < d) (hdδ : d < δ/4)
    (hw : w ≤ d/4) (hbot : -(M-1)+2*d ≤ u.im-δ) (htop : v.im+δ ≤ M-1-2*d)
    (hx : x ∈ subject a u v δ M w d b) (hy : y ∈ base a u v δ M) :
    d ≤ a.val*‖x-y‖ := by
  obtain ⟨hl,hu⟩ := height_bounds (δ := δ) huv (by linarith only [hd,hdδ]) b
  obtain ⟨hxl,hxu⟩ := abs_le.mp hx.1.2.1
  have hh0 : d ≤ location a x 2 + (M-1) := by linarith only [hxl,hl,hbot,hw,hd]
  have hh1 : d ≤ (M-1) - location a x 2 := by linarith only [hxu,hu,htop,hw,hd]
  obtain ⟨hy₀,hy | hy⟩ := mem_base_iff.mp hy
  · have hy' := inner_iff.mp hy
    have hx' : ¬ (u.re-2*δ ≤ location a x 1 ∧ location a x 1 ≤ v.re+2*δ) := by
      intro h
      have hc : Complex.mk (location a x 1) (location a x 2) ∈ inner u v δ :=
        inner_iff.mpr ⟨h, by linarith only [hxl,hl,hw,hd,hdδ],
          by linarith only [hxu,hu,hw,hd,hdδ]⟩
      exact hx.1.2.2 (mem_base_iff.mpr ⟨hx.1.1,Or.inl hc⟩)
    refine le_trans ?_ (coordinate_distance 1)
    rcases not_and_or.mp hx' with h | h
    · exact across_edge (Or.inr ⟨(lt_of_not_ge h).le,hy'.1.1⟩) (hx.2 1)
    · exact across_edge (Or.inl ⟨hy'.1.2,(lt_of_not_ge h).le⟩) (hx.2 2)
  · change ¬ ((-(M-1) ≤ location a y 1 ∧ location a y 1 ≤ M-1) ∧
      (-(M-1) ≤ location a y 2 ∧ location a y 2 ≤ M-1)) at hy
    rcases not_and_or.mp hy with h | h
    · obtain ⟨hlo,hhi⟩ := abs_le.mp (band_frame hx.1).1
      refine le_trans ?_ (coordinate_distance 1)
      rcases not_and_or.mp h with h | h
      · exact across_edge (Or.inl ⟨(lt_of_not_ge h).le,hlo⟩) (hx.2 0)
      · exact across_edge (Or.inr ⟨hhi,(lt_of_not_ge h).le⟩) (hx.2 3)
    · refine le_trans ?_ (coordinate_distance 2)
      rcases not_and_or.mp h with h | h
      · exact (show d ≤ location a x 2-location a y 2 by
          linarith only [hh0,lt_of_not_ge h]).trans (le_abs_self _)
      · exact (show d ≤ -(location a x 2-location a y 2) by
          linarith only [hh1,lt_of_not_ge h]).trans (neg_le_abs _)

/-- The strip interiors inherit the separation of the two strips. -/
theorem subject_subject (huv : u.im ≤ v.im) (hw : 4*w+d ≤ 2*δ)
    (hbc : b ≠ c) (hx : x ∈ subject a u v δ M w d b)
    (hy : y ∈ subject a u v δ M w d c) : d ≤ a.val*‖x-y‖ := by
  obtain ⟨hxl,hxu⟩ := abs_le.mp hx.1.2.1
  obtain ⟨hyl,hyu⟩ := abs_le.mp hy.1.2.1
  refine le_trans ?_ (coordinate_distance 2)
  fin_cases b <;> fin_cases c
  · exact (hbc rfl).elim
  · change location a x 2-(u.im-δ) ≤ 2*w at hxu
    change -(2*w) ≤ location a y 2-(v.im+δ) at hyl
    exact (show d ≤ -(location a x 2-location a y 2) by
      linarith only [huv,hw,hxu,hyl]).trans (neg_le_abs _)
  · change -(2*w) ≤ location a x 2-(v.im+δ) at hxl
    change location a y 2-(u.im-δ) ≤ 2*w at hyu
    exact (show d ≤ location a x 2-location a y 2 by
      linarith only [huv,hw,hxl,hyu]).trans (le_abs_self _)
  · exact (hbc rfl).elim

/-- Any site of either strip is separated from a test whose vertical
support stays within the stated enlargement of the original rectangle. -/
theorem band_test (hw : 2*w ≤ δ/4) (hx : x ∈ band a u v δ M w b)
    (hyl : u.im-δ/2 ≤ a.val*(y 2 : ℝ)) (hyu : a.val*(y 2 : ℝ) ≤ v.im+δ/2) :
    δ/4 ≤ a.val*‖x-y‖ := by
  change u.im-δ/2 ≤ location a y 2 at hyl
  change location a y 2 ≤ v.im+δ/2 at hyu
  obtain ⟨hxl,hxu⟩ := abs_le.mp hx.2.1
  refine le_trans ?_ (coordinate_distance 2)
  fin_cases b
  · change location a x 2-(u.im-δ) ≤ 2*w at hxu
    exact (show δ/4 ≤ -(location a x 2-location a y 2) by
      linarith only [hw,hxu,hyl]).trans (neg_le_abs _)
  · change -(2*w) ≤ location a x 2-(v.im+δ) at hxl
    exact (show δ/4 ≤ location a x 2-location a y 2 by
      linarith only [hw,hxl,hyu]).trans (le_abs_self _)

theorem subject_test (hdδ : d ≤ δ/4) (hw : 2*w ≤ δ/4)
    (hx : x ∈ subject a u v δ M w d b)
    (hyl : u.im-δ/2 ≤ a.val*(y 2 : ℝ)) (hyu : a.val*(y 2 : ℝ) ≤ v.im+δ/2) :
    d ≤ a.val*‖x-y‖ :=
  hdδ.trans (band_test hw hx.1 hyl hyu)

theorem endpoint_test (hw : 2*w ≤ δ/4) (hx : x ∈ endpoint a u v δ M w d b e)
    (hyl : u.im-δ/2 ≤ a.val*(y 2 : ℝ)) (hyu : a.val*(y 2 : ℝ) ≤ v.im+δ/2) :
    δ/4 ≤ a.val*‖x-y‖ :=
  band_test hw hx.1 hyl hyu

theorem endpoint_diameter (hd : 0 ≤ d) (hw : 4*w ≤ 2*d)
    (hx : x ∈ endpoint a u v δ M w d b e) (hy : y ∈ endpoint a u v δ M w d b e) :
    a.val*‖x-y‖ ≤ 2*d := by
  have hcoord (k : Fin 3) : |location a x k-location a y k| ≤ 2*d := by
    fin_cases k
    · simpa [location, hx.1.1, hy.1.1] using mul_nonneg zero_le_two hd
    · change |location a x 1-location a y 1| ≤ 2*d
      obtain ⟨hxl,hxu⟩ := abs_le.mp hx.2
      obtain ⟨hyl,hyu⟩ := abs_le.mp hy.2
      exact abs_le.mpr ⟨by linarith only [hxl,hyu], by linarith only [hyl,hxu]⟩
    · change |location a x 2-location a y 2| ≤ 2*d
      obtain ⟨hxl,hxu⟩ := abs_le.mp hx.1.2.1
      obtain ⟨hyl,hyu⟩ := abs_le.mp hy.1.2.1
      exact abs_le.mpr ⟨by linarith only [hxl,hyu,hw], by linarith only [hyl,hxu,hw]⟩
  rw [mul_comm, ← le_div_iff₀ a.property]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (mul_nonneg zero_le_two hd) a.property.le)).mpr fun k => ?_
  rw [Int.norm_eq_abs, Pi.sub_apply, Int.cast_sub, le_div_iff₀ a.property, mul_comm]
  have h := hcoord k
  simpa only [location, ← mul_sub, abs_mul, abs_of_pos a.property] using h

/-- A nonempty endpoint piece can use any of its own sites as center. -/
theorem endpoint_center (hd : 0 ≤ d) (hw : 4*w ≤ 2*d)
    (hn : (endpoint a u v δ M w d b e).Nonempty) :
    ∃ o ∈ endpoint a u v δ M w d b e,
      ∀ x ∈ endpoint a u v δ M w d b e, a.val*‖x-o‖ ≤ 2*d := by
  obtain ⟨o,ho⟩ := hn
  exact ⟨o,ho,fun _ hx => endpoint_diameter hd hw hx ho⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Seam.Geometry
end
