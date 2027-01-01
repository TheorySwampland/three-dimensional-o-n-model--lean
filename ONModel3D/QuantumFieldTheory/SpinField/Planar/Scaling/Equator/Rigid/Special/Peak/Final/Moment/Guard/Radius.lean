module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Guard.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trim.Integral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A rough price within a prescribed annulus depends only on its two radii. -/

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


variable {U : ℝ}

theorem radial (hR : 1 ≤ R) (hd : R⁻¹ ≤ ‖F.position z‖) :
    price F R z ≤ R^34 := by
  have hp := zero_lt_one.trans_le hR
  have hv : R⁻¹ ≤ Trial.radius F z := le_min (inv_le_one_of_one_le₀ hR) hd
  refine (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos (inv_pos.mpr hp) hv
      (by norm_num : -(4:ℝ) ≤ 0)) (by positivity : 0 ≤ R^30)).trans_eq ?_
  rw [inv_rpow hp.le,rpow_neg hp.le,inv_inv,show R^(4:ℝ)=R^(4:ℕ) by norm_cast,← pow_add]

variable (h : Room F Y w M a q p C l H R f g ω z)
include h

theorem magnitude (ht : t ∈ Icc (0:ℝ) 1) (hd : R⁻¹ ≤ ‖F.position z‖) :
    |F.pair w.u w.v z (affine f g t) ω / a^2| ≤ R^69 := by
  have hr : 1 ≤ R := le_trans (by norm_num) h.budget.base
  have hp := zero_lt_one.trans_le hr
  have hv := price_nonneg F R z
  have hs := radial hr hd
  have hg := (h.data.uniform _ ht)
  have hm := coupled h.packet h.inner hg
  rw [Trial.hole,← mul_assoc,Y.ratio] at hm
  have hw := wall h.packet h.pos h.amp h.data h.length h.inner h.outer h.size h.budget ht
  rw [Source.Cloud.pair_leg]
  exact (hm.cov hw.1 hw.2.1).trans
    ((mul_le_mul (mul_le_mul h.budget.separate hs hv hp.le) hs hv (by positivity)).trans_eq
      (by ring))

theorem difference (ht : t ∈ Icc (0:ℝ) 1) (hd : R⁻¹ ≤ ‖F.position z‖) :
    |(F.pair w.u w.v z (affine f g t) ω - F.pair w.u w.v z f ω) / a^2| ≤ R^70 := by
  have hi : 2 ≤ R := le_trans (by norm_num) h.budget.base
  have hp : 0 < R := by linarith only [hi]
  have hz := magnitude h (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩) hd
  rw [affine,zero_smul,add_zero] at hz
  rw [sub_div]
  exact (abs_sub ..).trans ((add_le_add (magnitude h ht hd) hz).trans
    (by rw [← two_mul,pow_succ' R 69]; exact mul_le_mul_of_nonneg_right hi (by positivity)))

end Guard

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
