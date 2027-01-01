module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Offset.Table
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The common reset cancels exactly, including a point placed at the second site. -/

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

namespace Setup

variable (h : Setup F Y w M a q p C l H R f ω g)
include h

theorem site_series (hz : Trim.useAt F w i R⁻¹ R z)
    (hv : v ∈ Icc w.v w.u) (e : Mode) :
    Series (R^35*l^(-(14:ℝ))) (entry F w a f ω g v e z) := by
  have he := ((h.move hv).curve_series (i := i) hz e).sub (h.curve_series hz e)
  refine he.mono ?_
  have hh := h.threshold.base
  have hr := zero_lt_one.trans_le h.threshold_one
  have hl := (h.run hz).line.ready.positive
  rw [← two_mul,← mul_assoc,pow_succ' R 34]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [hh]) (by positivity)) (by positivity)

theorem real_difference (hz : Trim.useAt F w i R⁻¹ R z)
    (hv : v ∈ Icc w.v w.u) (ht : t ∈ Icc (0:ℝ) (1/2)) (e : Mode) :
    let b := Trial.hole F Y z
    let f' := affine f g (t/2)
    |Endpoint.pair F a w.u v z f' ω e - Endpoint.pair F a w.u w.v z f' ω e| ≤
      2*(3*Y.D*Endpoint.cash h.table*Endpoint.cash h.table*b^(-(10:ℝ))*v^(Y.σ/2)) := by
  intro b f'
  have hu := h.run hz
  have hw := h.shifted hz hv
  have hr := hw.line.right
  have hi := Endpoint.comparison hu h.exponent hr ht e
  have hj := Endpoint.comparison hw h.exponent hr ht e
  have he : Endpoint.moved F a w.u w.v v z f' ω e = Endpoint.moved F a w.u v v z f' ω e := by
    simp only [Endpoint.moved,Endpoint.replace,max_eq_right hv.1,max_self]

  unfold f' at he
  rw [he] at hi
  rw [abs_sub_comm] at hj
  rw [two_mul]
  exact (abs_sub_le ..).trans (add_le_add hj hi)

theorem entry_bound (hz : Trim.useAt F w i R⁻¹ R z)
    (hv : v ∈ Icc w.v w.u) (ht : t ∈ Icc (0:ℝ) (1/2)) (e : Mode) :
    |entry F w a f ω g v e z t| ≤ R^61*v^(Y.σ/2) := by
  have hx := h.run hz
  have hy := h.real_difference hz hv ht e
  have hm : |partition F f g t| ≤ 8*Y.P.C^2 :=
    (series_bound hx.envelope.mass ht).trans_eq (by ring)
  simp only [entry,Endpoint.curve,widen,← sub_mul,abs_mul]
  refine (mul_le_mul hy hm (abs_nonneg _) ((abs_nonneg _).trans hy)).trans ?_
  have hr := h.threshold.base
  have h₂ : Power R 1 2 := Power.const hr (by norm_num) (by norm_num)
  have h₃ : Power R 1 3 := Power.const hr (by norm_num) (by norm_num)
  have h₈ : Power R 1 8 := Power.const hr (by norm_num) (by norm_num)
  have hd := Power.base hr Y.separate.pos.le h.threshold.separate
  have hb := h.threshold.inverse rfl hz.2.1.le
  have hc := Endpoint.power h.threshold h.packet.budget h.sign h.holder (F.mass f)
  have hp := h₈.mul (Power.base hr (sq_nonneg _) h.mass)
  have ht' := (h₂.mul ((((h₃.mul hd).mul hc).mul hc).mul (hb.pow 10))).mul hp
  have hs := hx.line.range.1.1
  have hv' := (h.shifted hz hv).line.ready.positive.trans_le
    (h.packet.aperture.trans hv.1)
  rw [rpow_neg hs.le,show Trial.hole F Y z^(10:ℝ)=Trial.hole F Y z^(10:ℕ) by norm_cast,← inv_pow,
    ← mul_assoc (2:ℝ),mul_right_comm _ (v^(Y.σ/2))]
  exact mul_le_mul_of_nonneg_right ht'.bound (rpow_nonneg hv'.le _)

end Setup
end Offset

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
