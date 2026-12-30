module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Inversion
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Inversion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The double cone over a disk of any radius, its spacelike complement and
the later timelike region, in the coordinates of the test functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open Projection (exterior)
open Projection.Inversion (region future plane point interval)
open Rigid.Special.Axis.Margin (wedgeCoordinates wedgeCoordinates_apply)
open UniqueCFT.Diamond (minkowski)
open UniqueCFT.Geometry

/-- The double cone over the disk of radius s. -/
def cone (s : ℝ) : Set (Point 2) := {x | |x 0| + ‖plane x‖ < s}

/-- The points at spacelike distance from the double cone. -/
def outer (s : ℝ) : Set (Point 2) := {x | s + |x 0| < ‖plane x‖}

/-- The points later than the whole double cone. -/
def later (s : ℝ) : Set (Point 2) := {x | s + ‖plane x‖ < x 0}

theorem cone_one : cone 1 = region := rfl
theorem later_one : later 1 = future := rfl

theorem plane_continuous : Continuous (plane : Point 2 → _) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_apply i.succ)

theorem cone_open (s : ℝ) : IsOpen (cone s) :=
  isOpen_lt ((continuous_apply 0).abs.add plane_continuous.norm) continuous_const

theorem outer_open (s : ℝ) : IsOpen (outer s) :=
  isOpen_lt (continuous_const.add (continuous_apply 0).abs) plane_continuous.norm

theorem image_open {D : Set (Point 2)} (h : IsOpen D) : IsOpen (wedgeCoordinates '' D) :=
  wedgeCoordinates.toHomeomorph.isOpenMap D h

theorem image_preimage (D : Set (Point 2)) : wedgeCoordinates ⁻¹' (wedgeCoordinates '' D) = D :=
  Set.preimage_image_eq _ wedgeCoordinates.injective

theorem plane_smul (c : ℝ) (x : Point 2) : plane (c • x) = c • plane x := rfl

theorem plane_square (x : Point 2) : ‖plane x‖ ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp [plane]

theorem cone_scale {s : ℝ} (hs : 0 < s) {x : Point 2} : s⁻¹ • x ∈ cone 1 ↔ x ∈ cone s := by
  change |s⁻¹ * x 0| + ‖plane (s⁻¹ • x)‖ < 1 ↔ |x 0| + ‖plane x‖ < s
  rw [plane_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),abs_mul,
    abs_of_pos (inv_pos.mpr hs),← mul_add,inv_mul_lt_iff₀ hs,mul_one]

theorem later_scale {s : ℝ} (hs : 0 < s) {x : Point 2} : s⁻¹ • x ∈ later 1 ↔ x ∈ later s := by
  change 1 + ‖plane (s⁻¹ • x)‖ < s⁻¹ * x 0 ↔ s + ‖plane x‖ < x 0
  rw [plane_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),← mul_lt_mul_iff_right₀ hs,
    mul_add,mul_one,mul_inv_cancel_left₀ hs.ne',mul_inv_cancel_left₀ hs.ne']

/-- A point spacelike to the unit double cone is at least as far as its rim. -/
theorem far_of_exterior {x : Point 2} (hx : x ∈ exterior region) : 1 + |x 0| ≤ ‖plane x‖ := by
  by_contra! h
  let p := ‖plane x‖
  let u := max 0 (1 - |x 0| / p)
  have hp : 0 ≤ p := norm_nonneg _
  have ht : 0 ≤ |x 0| := abs_nonneg _
  have hu : 0 ≤ u := le_max_left _ _
  have hu' : u ≤ 1 := max_le zero_le_one (sub_le_self _ (div_nonneg ht hp))
  have h₁ : u * p < 1 := by
    rcases hp.eq_or_lt with hz | hz
    · rw [← hz,mul_zero]
      exact one_pos
    rw [max_mul_of_nonneg _ _ hp,zero_mul,sub_mul,one_mul,div_mul_cancel₀ _ hz.ne']
    exact max_lt one_pos (by linarith only [h])
  have h₂ : (1-u) * p ≤ |x 0| := by
    rcases hp.eq_or_lt with hz | hz
    · rw [← hz,mul_zero]
      exact ht
    have hh : 1 - |x 0| / p ≤ u := le_max_right _ _
    calc
      (1-u) * p ≤ (|x 0| / p) * p := mul_le_mul_of_nonneg_right (by linarith only [hh]) hp
      _ = _ := div_mul_cancel₀ _ hz.ne'
  let y : Point 2 := ![0,u * x 1,u * x 2]
  have hy : plane y = u • plane x := by
    ext i
    fin_cases i <;> simp [plane,y]
  have hm : y ∈ region := by
    change |y 0| + ‖plane y‖ < 1
    rw [hy,norm_smul,Real.norm_of_nonneg hu,show y 0 = 0 from rfl,abs_zero,zero_add]
    exact h₁
  have hq := hx y hm
  have hd : plane (y - x) = (u-1) • plane x := by
    rw [show plane (y - x) = plane y - plane x by rfl,hy,sub_smul,one_smul]
  have hs (z : Point 2) : square z = -minkowski z z := by
    simp [square,metric,Matrix.mulVec_diagonal,dotProduct,Fin.sum_univ_succ,minkowski]
    ring
  rw [Spacelike,hs,interval,hd,norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hu'),
    show (y - x) 0 = -x 0 by simp [y],abs_neg] at hq
  have hh := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hu') hp) h₂ 2
  have he : -(u-1) * ‖plane x‖ = (1-u) * p := by ring
  rw [he] at hq
  linarith only [hh,hq]

/-- The two regions are spacelike to each other. -/
theorem cone_apart (s : ℝ) {p q : Wedge.Point} (hp : p ∈ wedgeCoordinates '' cone s)
    (hq : q ∈ wedgeCoordinates '' outer s) : Wedge.spacelike p q := by
  obtain ⟨x,hx,rfl⟩ := hp
  obtain ⟨y,hy,rfl⟩ := hq
  rw [wedgeCoordinates_apply,wedgeCoordinates_apply,Wedge.spacelike_iff]
  change |x 0| + ‖plane x‖ < s at hx
  change s + |y 0| < ‖plane y‖ at hy
  have hd : ‖plane y‖ - ‖plane x‖ ≤ ‖plane (x - y)‖ := by
    rw [show plane (x - y) = plane x - plane y by rfl,norm_sub_rev]
    exact norm_sub_norm_le _ _
  have ht : |x 0 - y 0| < ‖plane (x - y)‖ := (abs_sub _ _).trans_lt (by linarith only [hx,hy,hd])
  have h := (sq_lt_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr ht
  rw [sq_abs,plane_square] at h
  exact h

/-- The inversion moves the spacelike part of the unit double cone outside. -/
theorem point_outer {x : Point 2} (hx : x ∈ region) (hm : minkowski x x < 0) :
    point false x ∈ outer 1 := by
  change 1 + |point false x 0| < ‖plane (point false x)‖
  rw [(Projection.Inversion.size false x).1,(Projection.Inversion.size false x).2,
    ← lt_sub_iff_add_lt,← mul_sub,lt_inv_mul_iff₀ (abs_pos.mpr hm.ne),mul_one,abs_of_neg hm]
  rw [interval] at hm ⊢
  have hh := (sq_lt_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (sub_neg.mp hm)
  exact (show -(|x 0| ^ 2 - ‖plane x‖ ^ 2) =
    (‖plane x‖ - |x 0|) * (|x 0| + ‖plane x‖) by ring).trans_lt
    (mul_lt_of_lt_one_right (sub_pos.mpr hh) hx)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
