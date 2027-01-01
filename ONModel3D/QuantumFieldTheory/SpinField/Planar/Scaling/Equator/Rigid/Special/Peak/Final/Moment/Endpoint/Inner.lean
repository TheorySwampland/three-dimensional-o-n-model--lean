module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Endpoint.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Marked endpoints with a slowly growing multiplier retain the same small-radius estimate. -/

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

namespace Endpoint

variable {B H M b l q r X p' : ℝ} {S : Schedule F.ν B} {z : Site}

open Moment.Trial (Run)
open Equator.Quiet.Profile.Insertion (Pricing Rate)
open Equator.Quiet.Profile.Price (Paid)

variable {ν : Construction.Mesh.Grid.Law} {j : Site} {d e V : ℝ}

variable {f' : Point 2 → ℝ} {mode : Mode} {flag : Bool}


open Moment.Trial (Length SourceData Budget schedule hole stage coupled source_zero regular)
open Equator.Quiet.Profile (Primitive Count)
open Equator.Quiet.Profile.Insertion (dyadicCost)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Variation (Power)

variable {G : Primitive.Control} {Y : Shell F.ν B G} {U R : ℝ}

theorem inner (h : Packet F Y w M a q p C l) (hh : 0 ≤ H) (hB : 0 ≤ B)
    (hf : SourceData f g B H) (hs : Length F w ω M p X)
    (hx : 1 ≤ X) (e : Mode) (he : Active e) (hj : Bound F e J)
    (hr : 100 ≤ R) (ht : t ∈ Icc (0:ℝ) (1/2)) (i : Fin 3) :
    |read F w a (affine f g (t/2)) ω (Trim.early F R⁻¹ J) i e| ≤
        4*Count.volumeCost*Y.D * cash (schedule Y hB hh (C*X^12) (F.mass f))^2 *
          Y.μ^(-(31/8:ℝ)) * dyadicCost Y.η * R^(-Y.η) := by
  have hp : 0 < R := by linarith only [hr]
  have hd : R⁻¹ ≤ 1/100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hr
  have hc := h.test.trans h.edge
  have hl := Near.depth_scale h
  have ha := pos_of_mul_pos_left ((by norm_num : (0:ℝ)<128).trans_le hl) (exp_pos _).le
  have hw := Near.cap_window ha (zero_lt_one.trans_le hc) (Weight.one F 1 0)
    (hd.trans (by simp [depth]))
  have hi : read F w a (affine f g (t/2)) ω (Trim.early F R⁻¹ J) i e =
      ∑ z ∈ box (F.extent w.L), F.ringMoment (Near.cap F w R⁻¹ (fun _ => 1)) i z *
        (J z * pair F a w.u w.v z (affine f g (t/2)) ω e) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Near.ring,Trim.early]
    split <;> ring
  rw [hi,rpow_neg hp.le]
  rcases le_total w.a R⁻¹ with h'|h'
  · have hu := sum h hh hB hf hs hx e he hj ht i h' hd hw
    rwa [inv_rpow hp.le] at hu
  have hm := Y.fraction.1
  have hk := zero_lt_one.trans_le (Equator.Quiet.Profile.Insertion.dyadicCost_ge Y.small.1)
  have hy := Y.separate.pos
  have ht' := Count.volumeCost_pos
  simp only [Frame.ringMoment,Near.cap_zero h' ha,zero_mul,Finset.sum_const_zero,abs_zero]
  positivity

end Endpoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
