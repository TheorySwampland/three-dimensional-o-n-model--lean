module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Size
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every point of the shrunken affine line is an admissible source for the
zeroth-order estimate, including the extended optical length bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile (codim)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing)
open QFTInfra.Foundation (Point)
open Source.Expansion (affine Series raw Segment)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {A B C R H K r M : ℝ}
    {F : Frame} {f g u ω b : Point 2 → ℝ} {P : Pricing F.ν B}
    {J : (Point 2 → ℝ) → ℝ → ℝ}

open Equator.Quiet.Profile.Transport
variable {a : Velocity}
open Equator.Quiet.Profile.Price (Hole)
open Source.Lattice (Window)
open Source.Expansion (Posted Mark Family)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {X : ℝ} {w : Window} {q : Hole} {z : Site}
open Source.Insertion (driveTest)

variable {D E m L B₀ : ℝ} {W : Point 2 → ℝ}

def enlarged (B : ℝ) := 2*B+2

theorem slope_affine {t : ℝ} (ht : |t| ≤ 1)
    (hf : ∀ x y, |f x-f y| ≤ D*dist x y) (hg : ∀ x y, |g x-g y| ≤ D*dist x y)
    (hE : 2*D ≤ E) (x y : Point 2) :
    |affine f g t x - affine f g t y| ≤ E*dist x y := by
  simp only [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [show f x+t*g x-(f y+t*g y) = f x-f y + t*(g x-g y) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  have hh := (mul_le_of_le_one_left (abs_nonneg (g x-g y)) ht).trans (hg x y)
  linarith only [hf x y,hh,mul_le_mul_of_nonneg_right hE (dist_nonneg (x := x) (y := y))]

namespace Data

variable (h : Data F B D E m W ω g)
include h

theorem range (ha : Uniform F.ν (n+1) A) (hA : A ≤ D) (hD : 2000 ≤ D)
    (t : ℝ) (ht : |t| ≤ 1) (x : Point 2) :
    affine (F.source W ω) (tangent F W ω g D) t x ∈ Icc (0:ℝ) (enlarged B) := by
  have hp := h.relative ha hA hD x
  have he := abs_le.mp (show |t*tangent F W ω g D x| ≤ F.source W ω x by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hp)
  simp only [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mem_Icc,enlarged]
  constructor <;> linarith only [he.1,he.2,(h.regular.range x).2]

theorem line (hν : IsFreeBoundaryState betaChi F.ν) (ha : Uniform F.ν (n+1) A)
    (hA : A ≤ D) (hB : B ≤ D) (hD : 2000 ≤ D) (hE : 2*D ≤ E) (hm : 6 ≤ m)
    (t : ℝ) (ht : |t| ≤ 1) :
    Ward.Regular (enlarged B) E m (affine (F.source W ω) (tangent F W ω g D) t)
      (affine ω (shrink D g) t) := by
  have hs := h.stem hν ha hA hB hD
  have hu : D⁻¹^9 ≤ D := by
    have hd : 1 ≤ D := by linarith only [hD]
    exact (pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hd))
      (inv_le_one_of_one_le₀ hd)).trans hd
  refine ⟨h.regular.smooth.add (contDiff_const.smul hs.smooth),
    h.regular.optical.add (contDiff_const.smul h.direction_smooth),h.range ha hA hD t ht,
    fun x hx => ?_,slope_affine ht h.regular.slope hs.slope hE,
    slope_affine ht h.regular.shift (fun x y => ((h.narrow hD).slope x y).trans
      (mul_le_mul_of_nonneg_right hu dist_nonneg)) hE,fun x hx => ?_⟩
  · have hl : D < ‖x‖ := by linarith only [hx,hE,hD]
    simp only [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      h.regular.support x hl.le,hs.support x hl,mul_zero,add_zero]
  simp only [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  linarith only [h.length x hx,hm,(mul_le_of_le_one_left (abs_nonneg _) ht).trans (h.norm hD x)]

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
