module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Guard.Scope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound the inner part at any prescribed radius before applying the remote-sensor estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)

variable {F : Frame} {w : Window} {f g k ω b W : Point 2 → ℝ} {x : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v : ℝ}

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
variable {C D p K L ε : ℝ}

open Equator.Quiet.Profile.Insertion (PositiveSource)
open Source.Expansion (Schedule Line)

namespace Guard

variable {B H M b l q r X p' : ℝ} {S : Schedule F.ν B} {z : Site}

open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G} {R : ℝ}


open Moment.Trial (Length SourceData Budget schedule hole stage coupled source_zero regular)
open Source.Cloud (leg)
open Equator.Quiet.Profile.Insertion (cut_zero)
open Variation (Power)

variable {c : Point 2}


open Moment.Trial (Resources near_source)

variable {η E U α : ℝ} {f' ω' : Point 2 → ℝ}


namespace Scope
variable (h : Scope F Y w M a q p C l H X D E K f g ω)
include h

theorem short (hr : X ≤ R) (hj : Suitable F 1 c J)
    (ht : t ∈ Icc (0:ℝ) 1) (i : Fin 3) :
    |reading F w a (affine f g t) ω (Trim.early F R⁻¹ J) i -
      reading F w a f ω (Trim.early F R⁻¹ J) i| ≤ X^26*R^(-Y.η) :=
  h.bounded hr hj (near_source h.data h.pos ht
    (by linarith only [Y.reserve,Y.small.2]) (h.packet.test.trans h.packet.edge)
    (h.length _ le_rfl) h.resources.inner.one) i

theorem rough (hr : X ≤ R) (hj : Suitable F 1 c J)
    (ht : t ∈ Icc (0:ℝ) 1) (i : Fin 3) :
    |reading F w a (affine f g t) ω (Trim.early F R J) i -
      reading F w a f ω (Trim.early F R J) i| ≤ R^77 := by
  have hU := h.resources
  have hx := hU.inner.one
  have hR := hx.trans hr
  have hp := zero_lt_one.trans_le hR
  have hw := h.packet.depth.trans h.packet.time
  have hd := (inv_le_one_of_one_le₀ hR).trans hR
  have hb (z : Site) : |Trim.early F R J z| ≤ 1 := by
    unfold Trim.early
    split
    · exact hj.elim (fun h => h.bound z) (fun h => (h z).trans (min_le_left ..))
    simp
  have hh := h.short hr hj ht i
  rw [Trim.reading_difference] at hh ⊢
  refine (Trim.bounded (one_le_mul_of_one_le_of_one_le hR (one_le_exp hw)) hd hb
    (by positivity : 0 ≤ R^70) ?_ (D := X^26*R^(-Y.η)) ?_ (E := 0) ?_).trans ?_

  · intro z hz
    exact difference (h.active hr hz) ht hz.2.1.le
  · rwa [Trim.nested hd]
  · rw [Trim.void]
    simp [Trim.integral]
  have he : R^(-Y.η) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hR (neg_nonpos.mpr Y.small.1.le)
  have hi : X^26*R^(-Y.η) ≤ R^76 :=
    (mul_le_of_le_one_right (pow_nonneg (zero_le_one.trans hx) _) he).trans
      ((pow_le_pow_left₀ (zero_le_one.trans hx) hr 26).trans (pow_le_pow_right₀ hR (by norm_num)))
  have h₁ : 27*9^3 ≤ R^2 := by
    have h₂ : 2000 ≤ R := hU.base.trans hr
    exact (by norm_num : (27:ℝ)*9^3 ≤ 2000^2).trans
      (pow_le_pow_left₀ (by norm_num) h₂ 2)
  have h₂ : 27*9^3*R^4*R^70 ≤ R^76 := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁
      (by positivity : 0 ≤ R^4)) (by positivity : 0 ≤ R^70)).trans_eq (by ring)
  have h₃ := mul_le_mul_of_nonneg_right
    ((by norm_num : (2:ℝ) ≤ 2000).trans (hU.base.trans hr)) (pow_nonneg hp.le 76)
  linarith only [hi,h₂,h₃]

end Scope
end Guard

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
