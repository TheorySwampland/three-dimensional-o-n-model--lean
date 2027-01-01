module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The prescribed coefficient bounds the area of every light band,
the compact remainder and the relative change of the core mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Source.Cloud (leg)
open Source.Insertion (cov)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

open Source.Tail
open Equator.Quiet.Profile.Price (Paid)
variable {X Y Z : Observable} {t k s J L P : ℝ}
    {n i j : ℕ}

open Source.Tail.Outer (field hole index region blank_commute)
open Source.Tail.Center (extra signal)
variable {W : ℝ}

open Moment.Unit (frame pull)
open Source.Tail.Band (Allow)
variable {U T : ℝ}

variable {V : ℝ}

open Gap.Infinity (reduced reduced_bounded pairing_average mean_average shift_scalar)
variable {I O b r : ℝ} {g₀ : Point 2 → ℝ}

open Source.Lattice (siteAt)
open Source.Tail.Band (Guard fits)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero cut_mem)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {f₀ : Point 2 → ℝ} {α β δ₀ η θ : ℝ}

open Fee (masked)
open Source.Reference (scalar)
open Source.Tail.Remove (Watch Observer Charged)
variable {S : Shell F.ν B G} {ε δ' p' r₀ N Q : ℝ}

def fee (ε β d : ℝ) := β*d^(-power ε)
def price (ε R : ℝ) := R^(-3+2*ε)
def result (ε R : ℝ) := price ε R*R^(-power ε)

namespace Limit
variable {S : Shell ν B G} {h : Rule S} (a₀ : Limit h ε A β)
include a₀

theorem unit : 1 ≤ β := by linarith only [a₀.large]

theorem pos : 0 < β := zero_lt_one.trans_le a₀.unit

theorem exponent : power ε ∈ Icc (1:ℝ) (5/4) := by
  unfold power
  constructor <;> linarith only [a₀.excess.small.1,a₀.excess.small.2]

theorem valid (hd : β ≤ d) : fee ε β d ∈ Ioc (0:ℝ) 1 := by
  have hp := a₀.pos
  have he := hp.trans_le hd
  have hi := rpow_le_rpow_of_exponent_le (a₀.unit.trans hd) (neg_le_neg a₀.exponent.1)
  rw [rpow_neg_one] at hi
  exact ⟨mul_pos hp (rpow_pos_of_pos he _),
    (mul_le_mul hd hi (by positivity) he.le).trans_eq (mul_inv_cancel₀ he.ne')⟩

theorem small (hd : β ≤ d) {x t : ℝ} (hx : x ≤ β) (ht : power ε ≤ t) :
    x*d^(-t) ≤ fee ε β d := by
  have hi := rpow_le_rpow_of_exponent_le (a₀.unit.trans hd) (neg_le_neg ht)
  exact mul_le_mul hx hi (rpow_nonneg (a₀.pos.le.trans hd) _) a₀.pos.le

theorem gap (hd : β ≤ d) : h.C*rate A h.J d ≤ fee ε β d := by
  refine le_trans (le_of_eq ?_) (a₀.small hd a₀.weak a₀.exponent.2)
  rw [show -(5/4:ℝ) = -5/4 by ring]
  unfold rate
  ring

theorem band_cost (hd : β ≤ d) : strength A 2 * (unitSize d)^(-5/4:ℝ) ≤ fee ε β d := by
  have hp := a₀.pos.trans_le hd
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (strength_pos a₀.source two_pos).le)
    (a₀.small hd a₀.dose a₀.exponent.2)
  rw [show -(5/4:ℝ) = -5/4 by ring]
  exact rpow_le_rpow_of_nonpos hp (by unfold unitSize; linarith only [hp]) (by norm_num)

theorem change (hd : β ≤ d) :
    Center.total*(h.C*A*(d/h.J)^(-5/4:ℝ)) ≤ fee ε β d := by
  have hp := a₀.pos.trans_le hd
  have hj := zero_lt_one.trans_le h.J_pos
  refine le_trans (le_of_eq ?_) (a₀.small hd a₀.mass a₀.exponent.2)
  rw [show (-5/4:ℝ) = -(5/4) by ring,div_rpow hp.le hj.le,
    div_eq_mul_inv (d^(-(5/4:ℝ))),← rpow_neg hj.le,neg_neg]
  ring

theorem error (hH : 0 ≤ H) {r : ℝ} (hr : 1 ≤ r) :
    totalCost S h.b h.C ε * H * Asymmetric.dose A r * r^ε ≤ β*H*result ε r := by
  have hp := zero_lt_one.trans_le hr
  have hs := rpow_le_rpow_of_exponent_le hr
    (show -(17/4:ℝ)+ε ≤ -3+2*ε + -power ε by unfold power; linarith only [a₀.excess.small.2])
  have hv := mul_le_mul a₀.restore hs (rpow_nonneg hp.le _) a₀.pos.le
  unfold result price Asymmetric.dose
  rw [rpow_add hp,rpow_add hp] at hv
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hv hH).trans_eq (by ring))

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
