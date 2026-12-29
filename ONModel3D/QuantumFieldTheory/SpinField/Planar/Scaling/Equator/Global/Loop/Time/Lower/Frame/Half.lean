module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Frame
public import UniqueCFT.Conformal.Spectrum.Rotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Half-planes in every direction and the tilted wedges they span. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set
open UniqueCFT.Geometry.Wedge (region opposite ofSpaceTime region_const)
open UniqueCFT.Geometry.Pulse (plane plane_eq)
open UniqueCFT.GNS.Spectrum (SpatialRotation.matrix SpatialRotation.proper)
open Equator.Rigid.Special.Axis.MagneticNet (wedge)
open Equator.Rigid.Special.Axis.Transfer (frame frame_apply lorentzFrame_apply)
open Equator.Rigid.Special.Axis.Margin (wedgeCoordinates wedgeCoordinates_apply)
open scoped ComplexConjugate

/-- The height above the line through b in the direction a. -/
def height (a : Circle) (b w : ℂ) : ℝ := (conj (a:ℂ) * (w - b)).im

theorem height_eq (a : Circle) (b w : ℂ) :
    height a b w = (a:ℂ).re * (w.im - b.im) - (a:ℂ).im * (w.re - b.re) := by
  simp [height]
  ring

theorem continuous_height (a : Circle) (b : ℂ) : Continuous (height a b) := by
  unfold height
  fun_prop

/-- The open half-plane on the left of an oriented line. -/
def side (a : Circle) (b : ℂ) : Set ℂ := {w | 0 < height a b w}

/-- The open half-plane on the right of an oriented line. -/
def far (a : Circle) (b : ℂ) : Set ℂ := {w | height a b w < 0}

theorem side_open (a : Circle) (b : ℂ) : IsOpen (side a b) :=
  isOpen_lt continuous_const (continuous_height a b)

theorem far_open (a : Circle) (b : ℂ) : IsOpen (far a b) :=
  isOpen_lt (continuous_height a b) continuous_const

private theorem chart (a : Circle) (b w : ℂ) :
    plane w = frame (plane b) (SpatialRotation.matrix a) (SpatialRotation.proper a)
      (ofSpaceTime 0 (height a b w)
        ((a:ℂ).re * (w.re - b.re) + (a:ℂ).im * (w.im - b.im))) := by
  have hl := UniqueCFT.GNS.Spectrum.SpatialRotation.length a
  rw [frame_apply,lorentzFrame_apply,wedgeCoordinates_apply,plane_eq,plane_eq,height_eq]
  have hs : wedgeCoordinates.symm (ofSpaceTime 0
      ((a:ℂ).re * (w.im - b.im) - (a:ℂ).im * (w.re - b.re))
      ((a:ℂ).re * (w.re - b.re) + (a:ℂ).im * (w.im - b.im))) =
        ![0,(a:ℂ).re * (w.im - b.im) - (a:ℂ).im * (w.re - b.re),
          (a:ℂ).re * (w.re - b.re) + (a:ℂ).im * (w.im - b.im)] := by
    rw [ContinuousLinearEquiv.symm_apply_eq,wedgeCoordinates_apply]
    rfl
  have hv (u v : ℝ) : (SpatialRotation.matrix a).mulVec ![0,u,v] =
      ![0,(a:ℂ).re * u + (a:ℂ).im * v,-(a:ℂ).im * u + (a:ℂ).re * v] := by
    funext i
    fin_cases i <;> simp [SpatialRotation.matrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  rw [hs,hv]
  have h₁ : (a:ℂ).re * ((a:ℂ).re * (w.im - b.im) - (a:ℂ).im * (w.re - b.re)) +
      (a:ℂ).im * ((a:ℂ).re * (w.re - b.re) + (a:ℂ).im * (w.im - b.im)) = w.im - b.im := by
    linear_combination (w.im - b.im) * hl
  have h₂ : -(a:ℂ).im * ((a:ℂ).re * (w.im - b.im) - (a:ℂ).im * (w.re - b.re)) +
      (a:ℂ).re * ((a:ℂ).re * (w.re - b.re) + (a:ℂ).im * (w.im - b.im)) = w.re - b.re := by
    linear_combination (w.re - b.re) * hl
  rw [h₁,h₂]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [ofSpaceTime]

theorem plane_side (a : Circle) (b : ℂ) :
    plane '' side a b ⊆ wedge (plane b) (SpatialRotation.matrix a) (SpatialRotation.proper a) := by
  rintro _ ⟨w,hw,rfl⟩
  rw [chart a b w]
  refine mem_image_of_mem _ ?_
  change _ ∈ region (UniqueCFT.Geometry.Wedge.const 0)
  rw [region_const]
  have h : 0 < height a b w := hw
  exact ⟨by simpa [ofSpaceTime] using h,by simpa [ofSpaceTime] using h⟩

theorem plane_far (a : Circle) (b : ℂ) :
    plane '' far a b ⊆ frame (plane b) (SpatialRotation.matrix a) (SpatialRotation.proper a) '' opposite 0 := by
  rintro _ ⟨w,hw,rfl⟩
  rw [chart a b w]
  refine mem_image_of_mem _ ?_
  change UniqueCFT.Geometry.Wedge.reflect _ ∈ region (-0)
  rw [neg_zero]
  change _ ∈ region (UniqueCFT.Geometry.Wedge.const 0)
  rw [region_const]
  have h : height a b w < 0 := hw
  exact ⟨by simpa [ofSpaceTime,UniqueCFT.Geometry.Wedge.reflect] using h,
    by simpa [ofSpaceTime,UniqueCFT.Geometry.Wedge.reflect] using h⟩

/-- A bounded set lies on the left of some line in each direction. -/
theorem exists_side {X : Set ℂ} (hX : Bornology.IsBounded X) (a : Circle) : ∃ b, X ⊆ side a b := by
  obtain ⟨C,hC⟩ := hX.exists_norm_le
  refine ⟨-((C + 1 : ℝ) : ℂ) * (Complex.I * a),fun w hw => ?_⟩
  have hn : |(conj (a:ℂ) * w).im| ≤ C := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul,RCLike.norm_conj,Circle.norm_coe,one_mul]
    exact hC w hw
  have he : height a (-((C + 1 : ℝ) : ℂ) * (Complex.I * a)) w = (conj (a:ℂ) * w).im + (C + 1) := by
    have hl := UniqueCFT.GNS.Spectrum.SpatialRotation.length a
    rw [height_eq]
    simp
    linear_combination (C + 1) * hl
  change 0 < height _ _ _
  rw [he]
  linarith only [(abs_le.mp hn).1]

/-- The right half-planes of two lines overlap unless the lines are opposite. -/
theorem far_overlap (a a' : Circle) (b b' : ℂ) (h : (a':ℂ) ≠ -a) :
    (far a b ∩ far a' b').Nonempty := by
  have hl := UniqueCFT.GNS.Spectrum.SpatialRotation.length a
  have hl' := UniqueCFT.GNS.Spectrum.SpatialRotation.length a'
  let q := 1 + ((a:ℂ).re * (a':ℂ).re + (a:ℂ).im * (a':ℂ).im)
  have hq : 0 < q := by
    by_contra hn
    apply h
    have hs : ((a:ℂ).re + (a':ℂ).re)^2 + ((a:ℂ).im + (a':ℂ).im)^2 ≤ 0 := by
      have he : ((a:ℂ).re + (a':ℂ).re)^2 + ((a:ℂ).im + (a':ℂ).im)^2 = 2*q := by
        simp only [q]
        linear_combination hl + hl'
      linarith only [he,hn]
    have h₁ : (a:ℂ).re + (a':ℂ).re = 0 := by
      nlinarith only [hs,sq_nonneg ((a:ℂ).re + (a':ℂ).re),sq_nonneg ((a:ℂ).im + (a':ℂ).im)]
    have h₂ : (a:ℂ).im + (a':ℂ).im = 0 := by
      nlinarith only [hs,sq_nonneg ((a:ℂ).re + (a':ℂ).re),sq_nonneg ((a:ℂ).im + (a':ℂ).im)]
    apply Complex.ext
    · rw [Complex.neg_re]
      linarith only [h₁]
    · rw [Complex.neg_im]
      linarith only [h₂]
  let c := |height a b 0| + |height a' b' 0| + 1
  let R := c/q
  have hR : R*q = c := div_mul_cancel₀ _ hq.ne'
  let w : ℂ := -(R:ℂ) * (Complex.I * (a + a'))
  have h₁ : height a b w = height a b 0 - c := by
    rw [← hR,height_eq,height_eq]
    simp [w,q]
    linear_combination (-R) * hl
  have h₂ : height a' b' w = height a' b' 0 - c := by
    rw [← hR,height_eq,height_eq]
    simp [w,q]
    linear_combination (-R) * hl'
  refine ⟨w,?_,?_⟩
  · change height a b w < 0
    rw [h₁]
    linarith only [le_abs_self (height a b 0),abs_nonneg (height a' b' 0),show c = _ from rfl]
  · change height a' b' w < 0
    rw [h₂]
    linarith only [le_abs_self (height a' b' 0),abs_nonneg (height a b 0),show c = _ from rfl]

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
