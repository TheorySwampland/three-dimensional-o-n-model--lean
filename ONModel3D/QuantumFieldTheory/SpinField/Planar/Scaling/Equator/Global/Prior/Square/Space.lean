module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Cell
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A rectangle over the rotated lattice

A frame is a rigid placement of the square lattice together with a
closed rectangle. The signed distance to the rectangle is read at the
planar projection of a site of the cubic lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Square

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Plane (place layer)

structure Frame where
  ω : Circle × ℂ
  x : ℝ
  y : ℝ
  l : ℝ
  t : ℝ
  hl : 0 ≤ l
  ht : 0 ≤ t

/-- The planar projection of a site. -/
def below (p : QFTModel.ONModel3D.Site) : Sweep.Site := ![p 1, p 2]

@[simp] theorem below_place (a : Sweep.Site) : below (place a) = a := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem place_height (a : Sweep.Site) : place a 0 = 0 := rfl

theorem position_sub (ω : Circle × ℂ) (i j : Sweep.Site) :
    ‖position ω i - position ω j‖ = ‖embed (i - j)‖ := by
  rw [position, position, ← map_sub, LinearIsometryEquiv.norm_map, add_sub_add_right_eq_sub, map_sub]

theorem coordinate_le (i : Sweep.Site) (k : Fin 2) : |(i k : ℝ)| ≤ ‖embed i‖ := by
  fin_cases k
  · simpa using Complex.abs_re_le_norm (embed i)
  · simpa using Complex.abs_im_le_norm (embed i)

theorem embed_le (i : Sweep.Site) : ‖embed i‖ ≤ |(i 0 : ℝ)| + |(i 1 : ℝ)| := by
  simpa using Complex.norm_le_abs_re_add_abs_im (embed i)

variable {p q : QFTModel.ONModel3D.Site}

theorem coordinate_norm (p : QFTModel.ONModel3D.Site) (k : Fin 3) : |(p k : ℝ)| ≤ ‖p‖ := by
  simpa [Int.norm_eq_abs] using norm_le_pi_norm p k

theorem position_le (ω : Circle × ℂ) (p q : QFTModel.ONModel3D.Site) :
    ‖position ω (below p) - position ω (below q)‖ ≤ 2 * ‖p - q‖ := by
  rw [position_sub]
  refine (embed_le _).trans ?_
  have h₁ := coordinate_norm (p - q) 1
  have h₂ := coordinate_norm (p - q) 2
  simp only [below, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂ ⊢
  linarith

theorem norm_le_of {r : ℝ} (hr : 0 ≤ r) (ω : Circle × ℂ) (h₀ : |((p 0 : ℝ) - q 0)| ≤ r)
    (h : ‖position ω (below p) - position ω (below q)‖ ≤ r) : ‖p - q‖ ≤ r := by
  rw [position_sub] at h
  have h₁ := (coordinate_le (below p - below q) 0).trans h
  have h₂ := (coordinate_le (below p - below q) 1).trans h
  refine (pi_norm_le_iff_of_nonneg hr).mpr fun k => ?_
  rw [Int.norm_eq_abs]
  fin_cases k
  · simpa using h₀
  · simpa [below] using h₁
  · simpa [below] using h₂

theorem mem_ball {o : QFTModel.ONModel3D.Site} {r : ℕ} : p ∈ move o (box r) ↔ ‖p - o‖ ≤ r := by
  rw [show p = o + (p - o) by abel, mem_move, box, Fintype.mem_piFinset,
    pi_norm_le_iff_of_nonneg r.cast_nonneg]
  refine forall_congr' fun k => ?_
  rw [Finset.mem_Icc, ← abs_le, Int.norm_eq_abs, add_sub_cancel_left]
  exact_mod_cast Iff.rfl

theorem mem_box {r : ℕ} : p ∈ box r ↔ ‖p‖ ≤ r := by
  have h := mem_ball (p := p) (o := 0) (r := r)
  rw [sub_zero] at h
  rw [← h]
  have hm := mem_move (Λ := box r) 0 p
  rw [zero_add] at hm
  exact hm.symm

namespace Frame

variable (F : Frame)

/-- The longest side of the rectangle. -/
def size : ℝ := max F.l F.t

/-- Signed distance to the rectangle at a planar site. -/
def u (i : Sweep.Site) : ℝ := level F.x F.y F.l F.t (position F.ω i)

/-- Signed distance to the rectangle at the projection of a site. -/
def v (p : QFTModel.ONModel3D.Site) : ℝ := F.u (below p)

theorem size_nonneg : 0 ≤ F.size := F.hl.trans (le_max_left _ _)

@[simp] theorem v_place (a : Sweep.Site) : F.v (place a) = F.u a := by rw [v, below_place]

theorem v_sub (p q : QFTModel.ONModel3D.Site) :
    |F.v p - F.v q| ≤ ‖position F.ω (below p) - position F.ω (below q)‖ :=
  level_lipschitz _ _ _ _ _ _

theorem v_lipschitz (p q : QFTModel.ONModel3D.Site) : |F.v p - F.v q| ≤ 2 * ‖p - q‖ :=
  (F.v_sub p q).trans (position_le _ _ _)

theorem depth (p : QFTModel.ONModel3D.Site) : -F.size ≤ 2 * F.v p := depth_le _ _ _ _ _

/-- The rectangle enlarged by e on every side. -/
def grow {e : ℝ} (he : 0 ≤ e) : Frame :=
  ⟨F.ω, F.x - e, F.y - e, F.l + 2 * e, F.t + 2 * e, by linarith [F.hl], by linarith [F.ht]⟩

theorem grow_u {e : ℝ} (he : 0 ≤ e) (i : Sweep.Site) : (F.grow he).u i = F.u i - e :=
  level_grow _ _ _ _ _ _

theorem grow_size {e : ℝ} (he : 0 ≤ e) : (F.grow he).size = F.size + 2 * e :=
  max_add_add_right _ _ _

/-- A bound for the sites near the rectangle. -/
def extent (m : ℝ) : ℝ := |F.x| + |F.y| + F.l + F.t + ‖F.ω.2‖ + 2 * m

theorem norm_le_extent {m : ℝ} (h : |F.v p| ≤ m) (h₀ : |(p 0 : ℝ)| ≤ m) : ‖p‖ ≤ F.extent m := by
  have hm : 0 ≤ m := (abs_nonneg _).trans h
  obtain ⟨h₃, h₄⟩ := max_le_iff.mp (abs_le.mp h).2
  obtain ⟨ha, hb⟩ := max_le_iff.mp h₃
  obtain ⟨hc, hd⟩ := max_le_iff.mp h₄
  let z := position F.ω (below p)
  have hx := abs_le.mp (le_refl |F.x|)
  have hy := abs_le.mp (le_refl |F.y|)
  have hr : |z.re| ≤ |F.x| + F.l + m := abs_le.mpr ⟨by linarith [F.hl], by linarith [F.hl]⟩
  have hi : |z.im| ≤ |F.y| + F.t + m := abs_le.mpr ⟨by linarith [F.ht], by linarith [F.ht]⟩
  have hz : ‖z‖ ≤ |F.x| + F.l + m + (|F.y| + F.t + m) :=
    (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hr hi)
  have he : ‖embed (below p)‖ ≤ ‖z‖ + ‖F.ω.2‖ := by
    have h := norm_sub_le (embed (below p) + F.ω.2) F.ω.2
    rw [add_sub_cancel_right] at h
    refine h.trans_eq ?_
    rw [show ‖z‖ = ‖embed (below p) + F.ω.2‖ from LinearIsometryEquiv.norm_map _ _]
  have hn : 0 ≤ ‖F.ω.2‖ := norm_nonneg _
  have hs : ‖embed (below p)‖ ≤ F.extent m := by unfold extent; linarith
  have hms : m ≤ F.extent m := by
    unfold extent
    linarith [abs_nonneg F.x, abs_nonneg F.y, F.hl, F.ht]
  refine (pi_norm_le_iff_of_nonneg (hm.trans hms)).mpr fun k => ?_
  rw [Int.norm_eq_abs]
  fin_cases k
  · exact h₀.trans hms
  · exact (coordinate_le (below p) 0).trans hs
  · exact (coordinate_le (below p) 1).trans hs

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Square
end
