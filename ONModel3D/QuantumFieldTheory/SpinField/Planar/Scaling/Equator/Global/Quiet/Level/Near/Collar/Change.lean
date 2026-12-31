module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Collar.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Flux.Disk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A compact source change that agrees with the reflected bridge
throughout the comparison ball. Its odd and even heights have the
same bounds as the corresponding cap increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Collar

open Critical Critical.Interaction Real Set
open QFTInfra.Foundation (Point)
open Local (Small)
open Near.Rim (odd even)
open scoped ContDiff

variable {s c Δ T d : ℝ} {x : Point 2}

def shape (d c s : ℝ) := reverse (bridge d c s)

def change (Δ T : ℝ) (hc : |c| < 1) (hs : 0 < s) (x : Point 2) : RealTest :=
  let a := shape (3-Δ) c s
  have ha : ContDiff ℝ ∞ (radial (3-Δ) T a) := (Radial.regular_bridge hc _ _).reverse.smooth _ _
  let b := fun y => radial (3-Δ) T a y - T*Sphere.weight (3-Δ) y
  have hb : ContDiff ℝ ∞ b := ha.sub (contDiff_const.mul (Sphere.smooth_weight _))
  ((Screen.mask_compact (mul_pos two_pos (gap_pos hs)) x).mul_right (f' := b)).toSchwartzMap
    ((Screen.mask_smooth _ _).mul hb)

theorem change_apply (Δ T : ℝ) (hc : |c| < 1) (hs : 0 < s) (x y : Point 2) :
    change Δ T hc hs x y = Screen.mask (2*gap s) x y *
      (radial (3-Δ) T (shape (3-Δ) c s) y - T * Sphere.weight (3-Δ) y) := rfl

theorem change_compact (Δ T : ℝ) (hc : |c| < 1) (hs : 0 < s) (x : Point 2) :
    HasCompactSupport ⇑(change Δ T hc hs x) :=
  (Screen.mask_compact (mul_pos two_pos (gap_pos hs)) x).mul_right

theorem change_eq (Δ T : ℝ) (hc : |c| < 1) (hs : 0 < s) (x y : Point 2)
    (hy : radius (y-x) ≤ 2*gap s) :
    radial (3-Δ) T (shape (3-Δ) c s) y = Local.field Δ T (change Δ T hc hs x) y := by
  rw [Local.field,change_apply,Screen.mask_one (mul_pos two_pos (gap_pos hs)) hy,one_mul,add_sub_cancel]

theorem changes (hd : 0 < d) (hc : |c| ≤ 1) (hs' : s ≤ 1/8) {z : ℝ} (hz : |-z| ≤ 2*(2*s)) :
    |shape d c s z - 1| ≤ 2 * Rim.slope d * (2*s) ∧
    |shape d c s z + shape d (-c) s z - 2| ≤ 8 * Rim.curve d * (2*s)^2 := by
  obtain ⟨h₁,h₂⟩ := Rim.both hd hc (by linarith only [hs'] : 2*s ≤ 1/4) hz
  have hh (a : ℝ) : |cut s (-z)*a| ≤ |a| := by
    rw [abs_mul,abs_of_nonneg (cut_range _ _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (cut_range _ _).2
  constructor
  · rw [shape,reverse,bridge,add_sub_cancel_left]
    exact (hh _).trans h₁
  rw [show shape d c s z + shape d (-c) s z - 2 =
    cut s (-z) * (cap d c (-z) + cap d (-c) (-z) - 2) by unfold shape reverse bridge; ring]
  exact (hh _).trans h₂

theorem change_small (hd : 0 < 3-Δ) (hT : 0 < T) (hc : |c| < 1)
    (hs : 0 < s) (hs' : s ≤ 1/8) (hx : |axis x| ≤ 3*s) :
    Small Δ x (2*gap s) (odd Δ T (2*s)) (change Δ T hc hs x) := by
  refine ⟨change_compact _ _ _ _ _,fun y => ?_⟩
  rw [change_apply]
  rcases le_total (radius (y-x)) (2*(2*gap s)) with hy|hy
  · have hh := (changes hd hc.le hs' (near_axis hs hx hy)).1
    have hm := (Screen.mask_mem (2*gap s) x y).1
    have hw := Sphere.weight_pos (3-Δ) y
    rw [radial,source,Function.comp_apply,← mul_sub_one,abs_mul,abs_of_nonneg hm,
      abs_mul,abs_of_pos (mul_pos hT hw)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (mul_pos hT hw).le) hm).trans ?_
    have hp := Rim.slope_pos hd
    unfold odd
    linarith only [show 0 ≤ Screen.mask (2*gap s) x y * (T*Sphere.weight (3-Δ) y) *
      (2 * Rim.slope (3-Δ) * (2*s)) by positivity]
  rw [Screen.mask_zero (mul_pos two_pos (gap_pos hs)) hy,zero_mul,abs_zero,mul_zero,zero_mul]

theorem pair_small (hd : 0 < 3-Δ) (hT : 0 < T) (hc : |c| < 1) (hc' : |-c| < 1)
    (hs : 0 < s) (hs' : s ≤ 1/8) (hx : |axis x| ≤ 3*s) :
    Small Δ x (2*gap s) (even Δ T (2*s)) (change Δ T hc hs x + change Δ T hc' hs x) := by
  refine ⟨(change_compact _ _ _ _ _).add (change_compact _ _ _ _ _),fun y => ?_⟩
  rw [add_apply,change_apply,change_apply,← mul_add]
  rcases le_total (radius (y-x)) (2*(2*gap s)) with hy|hy
  · have hh := (changes hd hc.le hs' (near_axis hs hx hy)).2
    have hm := (Screen.mask_mem (2*gap s) x y).1
    have hw := Sphere.weight_pos (3-Δ) y
    rw [abs_mul,abs_of_nonneg hm,
      show radial (3-Δ) T (shape (3-Δ) c s) y - T*Sphere.weight (3-Δ) y +
        (radial (3-Δ) T (shape (3-Δ) (-c) s) y - T*Sphere.weight (3-Δ) y) =
        T*Sphere.weight (3-Δ) y * (shape (3-Δ) c s (axis y) + shape (3-Δ) (-c) s (axis y) - 2) by
          simp only [radial,source,Function.comp_apply]; ring,
      abs_mul,abs_of_pos (mul_pos hT hw)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (mul_pos hT hw).le) hm).trans ?_
    have hp := Rim.curve_pos hd
    unfold even
    linarith only [show 0 ≤ Screen.mask (2*gap s) x y * (T*Sphere.weight (3-Δ) y) *
      (8 * Rim.curve (3-Δ) * (2*s)^2) by positivity]
  rw [Screen.mask_zero (mul_pos two_pos (gap_pos hs)) hy,zero_mul,abs_zero,mul_zero,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Collar
end
