module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Endpoint.Local
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sum the absolute short-range contribution of a marked endpoint on dyadic annuli. -/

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

theorem sum (h : Packet F Y w M a q p C l) (hh : 0 ≤ H) (hB : 0 ≤ B)
    (hf : SourceData f g B H) (hs : Length F w ω M p X)
    (hx : 1 ≤ X) (e : Mode) (he : Active e) (hj : Bound F e J)
    (ht : t ∈ Icc (0:ℝ) (1/2)) (i : Fin 3)
    (hd : w.a ≤ d) (hd' : d ≤ 1/100) {n : ℕ} {V : Site → ℝ}
    (hv : F.RadialWindow n w.a d V) :
    |∑ z ∈ box n, F.ringMoment V i z *
      (J z * pair F a w.u w.v z (affine f g (t/2)) ω e)| ≤
        4*Count.volumeCost*Y.D * cash (schedule Y hB hh (C*X^12) (F.mass f))^2 *
          Y.μ^(-(31/8:ℝ)) * dyadicCost Y.η * d^Y.η := by
  have hr := Near.depth_scale h
  have ha := pos_of_mul_pos_left ((by norm_num : (0:ℝ)<128).trans_le hr) (exp_pos _).le
  have hp := Count.volumeCost_pos
  have hy := Y.separate.pos
  have hm := Y.fraction.1
  refine hv.series ha hd hr (by positivity) Y.small.1 i ?_
  intro r h₁ W hW
  have h₂ := ha.trans_le h₁.1
  have h₃ := h₁.2.trans hd'
  have h₄ := hr.trans (mul_le_mul_of_nonneg_right h₁.1 (exp_pos _).le)
  refine (Near.absolute hW h₂ h₄ (by positivity)
    (fun z hz => pointwise h hh hB hf hs hx e he hj ht (h₁.1.trans hz.1)
      (hz.2.trans (by linarith only [h₃])) hz.1 h₂) i).trans ?_

  have h₅ : r^(4:ℕ)*r^(-(31/8:ℝ)) ≤ r^Y.η := by
    rw [← rpow_natCast,← rpow_add h₂]
    exact rpow_le_rpow_of_exponent_ge h₂ (by linarith only [h₃])
      (by push_cast; linarith only [Y.small.2])
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left h₅
    (by positivity : 0 ≤ 4*Count.volumeCost*Y.D *
      cash (schedule Y hB hh (C*X^12) (F.mass f))^2 * Y.μ^(-(31/8:ℝ))))
  ring

end Endpoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
