module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Offset.Site
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A rate uniform in the choice of point or scalar at both ends, before shrinking the physical aperture. -/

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

namespace Offset

variable {B H M b l q r X p' : ℝ} {S : Schedule F.ν B} {z : Site}

open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G} {R : ℝ}


open Moment.Trial (Length SourceData Budget schedule)
open Source.Tail (Patch)
open Variation (Power)
open Moment.Endpoint (Mode)

private theorem collect {n : ℕ} (hr : 2000 ≤ R) (hn : n ≤ 94) (hk : 0 ≤ K) :
    27*9^3*R^4*(R^n*K) ≤ R^100*K := by
  have hp : 1 ≤ R := by linarith only [hr]
  have hh : 27*9^3 ≤ R^2 := (by norm_num : (27:ℝ)*9^3 ≤ 2000^2).trans
    (pow_le_pow_left₀ (by norm_num) hr 2)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hk
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
    (pow_nonneg (zero_le_one.trans hp) _)) (pow_nonneg (zero_le_one.trans hp) _)).trans ?_
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ hp (by omega)

theorem Setup.rates (h : Setup F Y w M a q p C l H R f ω g) (hv : v ∈ Icc w.v w.u)
    (hj : ∀ z, |J z| ≤ 1) (i : Fin 3) (e : Mode) : Rates F w a f ω g J i v e R l Y.σ := by
  have hr := h.threshold_one
  have hp := zero_lt_one.trans_le hr
  have hl := (exp_pos _).trans_le h.packet.range
  have hv' := hl.trans_le (h.packet.aperture.trans hv.1)
  have hm := one_le_mul_of_one_le_of_one_le hr (one_le_exp (h.packet.depth.trans h.packet.time))
  unfold Rates
  rw [h.whole]
  constructor
  · exact (sum_charge hm hj (by positivity) (fun _ hz => h.site_series hz hv e)).mono
      (collect h.threshold.base (by norm_num) (by positivity))
  intro t ht
  exact (Trim.integrate hm hj (by positivity)
    (T := fun z => entry F w a f ω g v e z t)
    (fun _ hz => h.entry_bound hz hv ht e)).trans
    (collect h.threshold.base (by norm_num) (by positivity))

end Offset

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
