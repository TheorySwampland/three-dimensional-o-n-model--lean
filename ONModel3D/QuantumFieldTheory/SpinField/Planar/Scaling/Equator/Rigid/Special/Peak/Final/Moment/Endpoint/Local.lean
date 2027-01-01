module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Endpoint.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Near.Value
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A point on either leg leaves an integrable power after the first spatial moment. -/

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

theorem factor_le (F : Frame) (e : Mode) (hz : ‖F.position z‖ ≤ 1) : factor F e z ≤ 2 := by
  unfold factor
  split
  · have hd : depth (F.position z) ≤ 2 := by unfold depth; linarith only [hz]
    exact (rpow_le_rpow_of_exponent_le (depth_one _) (by norm_num : (1/16:ℝ) ≤ 1)).trans
      ((rpow_one _).le.trans hd)
  exact one_le_two

theorem pointwise (h : Packet F Y w M a q p C l) (hh : 0 ≤ H) (hB : 0 ≤ B)
    (hf : SourceData f g B H) (hs : Length F w ω M p X)
    (hx : 1 ≤ X) (e : Mode) (he : Active e) (hj : Bound F e J)
    (ht : t ∈ Icc (0:ℝ) (1/2)) (hz : w.a ≤ ‖F.position z‖) (hu : ‖F.position z‖ ≤ 1)
    (hr : r ≤ ‖F.position z‖) (hp : 0 < r) :
    |J z * pair F a w.u w.v z (affine f g (t/2)) ω e| ≤
      2*(Y.D*cash (schedule Y hB hh (C*X^12) (F.mass f))^2) *
        (Y.μ^(-(31/8:ℝ))*r^(-(31/8:ℝ))) := by
  have hl := h.test.trans h.edge
  have hi := actual_line h hB hh hf hs hz (hu.trans (by linarith only [hl])) (hu.trans hx)
  have ht' : t/2 ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg ht.1 zero_le_two,by linarith only [ht.2]⟩
  have hσ : Y.σ ≤ 1/8 := by linarith only [Y.reserve,Y.small.2]
  have hq : q ≤ 1/8 := by linarith only [hσ,show q ≤ Y.σ/2 from hi.slow]

  have hn := nearby hi hq he (hf.uniform _ ht')
    (fun j _ => regular hf hh ht' hσ (stage h hz).2.2.1 j) (coupled h hz (hf.uniform _ ht'))
  rw [abs_mul]
  refine (mul_le_mul ((hj z).trans (factor_le F e hu)) hn
    (abs_nonneg _) zero_le_two).trans ?_
  let S := schedule Y hB hh (C*X^12) (F.mass f)
  have hm := Y.fraction.1
  have hc : hole F Y z = Y.μ * ‖F.position z‖ := by rw [hole,Trial.radius,min_eq_right hu]
  rw [hc,mul_rpow hm.le (norm_nonneg _)]
  have hd := Y.separate.pos
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hp hr
      (by norm_num : -(31/8:ℝ) ≤ 0)) (rpow_nonneg hm.le _))
      (by positivity : 0 ≤ 2*(Y.D*cash S^2)))
  change 2*(Y.D*cash S*cash S*_) = _
  ring

end Endpoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
