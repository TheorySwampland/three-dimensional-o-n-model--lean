module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Guard.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reduce the inward end of a perturbed reading using constants independent of the working radius. -/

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

variable {η E U α d : ℝ} {f' ω' : Point 2 → ℝ}

structure Scope (F : Frame) (Y : Shell F.ν B G) (w : Window)
    (M a q p C l H X D E K : ℝ) (f g ω : Point 2 → ℝ) : Prop where
  packet : Packet F Y w M a q p C l
  pos : 0 ≤ H
  amp : 1 ≤ B
  data : SourceData f g B H
  length : ∀ R ≥ X, Length F w ω M p R
  resources : Resources Y C H D E K X
  exchange : F.NearExchange Y M a w.v D p

namespace Scope
variable (h : Scope F Y w M a q p C l H X D E K f g ω)
include h

theorem active (hr : X ≤ R) (hz : Trim.useAt F w i d R z) :
    Room F Y w M a q p C l H R f g ω z := by
  have hi := h.packet
  have hl := zero_lt_one.trans_le (hi.test.trans hi.edge)
  have hb := Trim.space hz (limits hi).1.1 hl
  exact ⟨hi,h.pos,h.amp,h.data,h.length _ hr,hb.1.le,hb.2.le,hz.2.2,h.resources.costs _ hr⟩

theorem bounded (hr : X ≤ R) (hj : Suitable F 1 c J)
    (hf : F.PairSource Y M p H (X^12) f' ω')
    (i : Fin 3) :
    |reading F w a f' ω' (Trim.early F R⁻¹ J) i -
      reading F w a f ω (Trim.early F R⁻¹ J) i| ≤ X^26*R^(-Y.η) := by
  have hU := h.resources
  have hx := hU.inner.one
  have hs := h.packet
  have ht := hs.test.trans hs.edge
  have hσ : Y.σ ≤ 1/8 := by linarith only [Y.reserve,Y.small.2]

  have h₀ := near_source h.data h.pos (show (0:ℝ) ∈ Icc 0 1 from
    ⟨le_rfl,zero_le_one⟩) hσ ht (h.length _ le_rfl) hx
  rw [affine,zero_smul,add_zero] at h₀
  have hp := zero_lt_one.trans_le (hx.trans hr)
  have hw : Y.W*R⁻¹ ≤ 1/8 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hp]
    linarith only [hU.margin,hr]
  have hc : R⁻¹ ≤ depth c / 100 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith only [hU.base,hr,le_mul_of_one_le_right hp.le (depth_one c)]
  have hm := Near.value hs h.exchange hU.inner.nonneg (inv_pos.mpr hp) hw hc
    (one_le_pow₀ hx (n := 12)) ((abs_of_nonneg h.pos).trans_le (hU.regular.trans
      (le_self_pow₀ hx (by norm_num : (12:ℕ) ≠ 0)))) (abs_of_nonneg
      (pow_nonneg (zero_le_one.trans hx) 12)).le hf h₀ hj i
  have hu := Power.base hU.base (zero_le_one.trans hx) le_rfl
  have hh := (hU.near.mul (hU.inner.mul ((hu.pow 12).pow 2))).bound
  rw [inv_rpow hp.le] at hm
  rw [rpow_neg hp.le]
  exact hm.trans (mul_le_mul_of_nonneg_right hh
    (inv_nonneg.mpr (rpow_nonneg hp.le _)))

end Scope
end Guard

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
