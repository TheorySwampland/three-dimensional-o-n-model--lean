module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a switch between arcs the point is on the normal meridian.
There the two defining functions have the same sign and their absolute
values differ by at most a factor of two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc

open Real Set
open scoped RealInnerProductSpace

variable {x y : Space}

theorem chord (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    1-⟪x,y⟫ = ‖y-x‖^2/2 := by
  rw [norm_sub_rev,norm_sub_sq_real,hx,hy]
  ring

theorem chord_bound (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ‖y-x‖ ≤ 1/100) :
    0 ≤ 1-⟪x,y⟫ ∧ 1-⟪x,y⟫ ≤ 1/20000 := by
  rw [chord hx hy]
  exact ⟨by positivity,by linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2]⟩

namespace Frame

variable (f : Frame) {a b t : ℝ} {p : ℝ × ℝ}

theorem score_chord (a : ℝ) (hy : ‖y‖ = 1) :
    f.score a y = a * (‖y-f.base‖^2/2) - ⟪f.normal,y⟫ := by
  rw [score_eq,chord f.norm_base hy]

theorem on_meridian (hy : ‖y‖ = 1) (hr : ‖y-f.base‖ ≤ 1/100)
    (hx : ⟪f.tangent,y⟫ = 0) :
    33*(1-⟪f.base,y⟫) ≤ |⟪f.normal,y⟫| := by
  obtain ⟨h₁,h₂⟩ := chord_bound f.norm_base hy hr
  have h := f.coordinates y
  rw [hx,real_inner_self_eq_norm_sq,hy] at h
  rw [← sq_le_sq₀ (mul_nonneg (by norm_num) h₁) (abs_nonneg _),sq_abs]
  linarith only [h,h₁,mul_le_mul_of_nonneg_left h₂ h₁]

theorem switch (ha : |a| ≤ 11) (hb : |b| ≤ 11)
    (hy : ‖y‖ = 1) (hr : ‖y-f.base‖ ≤ 1/100) (hx : ⟪f.tangent,y⟫ = 0) :
    min (2*f.score a y) (f.score a y/2) ≤ f.score b y := by
  have hz := f.on_meridian hy hr hx
  have he := (chord_bound f.norm_base hy hr).1
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp ha).2 he
  have h₃ := mul_le_mul_of_nonneg_right (abs_le.mp hb).1 he
  rw [score_eq,score_eq]
  by_cases h : 0 ≤ ⟪f.normal,y⟫
  · rw [abs_of_nonneg h] at hz
    exact min_le_of_left_le (by linarith only [h₂,h₃,hz])
  rw [abs_of_nonpos (le_of_not_ge h)] at hz
  exact min_le_of_right_le (by linarith only [h₂,h₃,hz])

/-- Signed depth using the supporting circle on the specified side. -/
def depth (p : ℝ × ℝ) (y : Space) :=
  if ⟪f.tangent,y⟫ ≤ 0 then f.score p.1 y else f.score p.2 y

/-- An open set described by a finite union of intersections of caps.
The cut is at level zero. Other levels give slightly thicker or thinner sets. -/
def panel (p : ℝ × ℝ) (t : ℝ) : Set Space :=
  {y | t < f.score p.1 y ∧ t < f.score p.2 y ∨
    ⟪f.tangent,y⟫ < 0 ∧ t < f.score p.1 y ∨
    0 < ⟪f.tangent,y⟫ ∧ t < f.score p.2 y}

theorem panel_open (p : ℝ × ℝ) (t : ℝ) : IsOpen (f.panel p t) := by
  have hs (a : ℝ) : IsOpen {y | t < f.score a y} :=
    isOpen_lt continuous_const (continuous_const.sub (continuous_const.inner continuous_id))
  have hl : IsOpen {y : Space | ⟪f.tangent,y⟫ < 0} :=
    isOpen_lt (continuous_const.inner continuous_id) continuous_const
  have hr : IsOpen {y : Space | 0 < ⟪f.tangent,y⟫} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  exact ((hs p.1).inter (hs p.2)).union ((hl.inter (hs p.1)).union (hr.inter (hs p.2)))

theorem panel_depth (h : y ∈ f.panel p t) : t < f.depth p y := by
  unfold depth
  rcases h with h|h|h
  · split
    · exact h.1
    · exact h.2
  · rw [ite_eq_left h.1.le]
    exact h.2
  rw [ite_eq_right h.1.not_ge]
  exact h.2

theorem depth_panel (ha : |p.1| ≤ 11) (hb : |p.2| ≤ 11)
    (hy : ‖y‖ = 1) (hr : ‖y-f.base‖ ≤ 1/100)
    (h : t < min (2*f.depth p y) (f.depth p y/2)) : y ∈ f.panel p t := by
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  have hu : t < f.depth p y := by linarith only [h₁,h₂]
  unfold depth at hu h
  rcases lt_trichotomy ⟪f.tangent,y⟫ 0 with hx|hx|hx
  · rw [ite_eq_left hx.le] at hu
    exact .inr (.inl ⟨hx,hu⟩)
  · rw [ite_eq_left hx.le] at hu h
    exact .inl ⟨hu,h.trans_le (f.switch ha hb hy hr hx)⟩
  rw [ite_eq_right hx.not_ge] at hu
  exact .inr (.inr ⟨hx,hu⟩)

theorem panel_iff (ha : |p.1| ≤ 11) (hb : |p.2| ≤ 11)
    (hy : ‖y‖ = 1) (hr : ‖y-f.base‖ ≤ 1/100) :
    y ∈ f.panel p 0 ↔ 0 < f.depth p y :=
  ⟨f.panel_depth,fun h => f.depth_panel ha hb hy hr
    (lt_min (mul_pos two_pos h) (half_pos h))⟩

end Frame
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc
end
