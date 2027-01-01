module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An unweighted point can use the absolute covariance transfer. Its
cost allows the power of the near displacement lost in changing unit. -/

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

variable {h : Rule S}

namespace Chart

variable (x : Chart F h w M a q p D l ε f ω z c A β d R H u v)
include x

theorem direct_point :
    |cov F f (F.point 0) (masked F a R z f)| ≤ β^3*d^power ε*result ε R := by
  have hv := (x.large_unit x.source le_rfl).cov S.P.free x.magnetic
    h.outer x.mesh x.enoughSpace
  have hh := x.price_pos
  have hd := rpow_pos_of_pos x.pos (power ε)
  have hr := zero_lt_one.trans_le x.room
  have hp := x.cost
  have he := mul_le_mul x.limit.remote (x.converted x.excess.outer)
    (by positivity) hp.le
  refine hv.trans ?_
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right he
    (mul_nonneg hp.le hh.le)).trans_eq (by unfold result; ring))

theorem point_estimate :
    |cov F f (F.point 0) (leg F a v z f ω)| ≤ β^4*H*d^power ε*result ε R := by
  have hh := x.magnetic.here.extend
    (F.region_mono 0 (show 1/10^9 ≤ R/10^7 by linarith only [x.sizeR]))
  have he := Fee.triangle x.pair hh x.farMask x.distant x.direct_point
  have hi : 1 ≤ d^power ε := one_le_rpow x.size (zero_le_one.trans x.limit.exponent.1)
  have hv := x.result_pos.le
  have hw := x.Hpos
  have hp := x.cost.le
  have ht := mul_nonneg (zero_le_one.trans hi) hv
  have hu := mul_nonneg hw ht
  have hg := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right x.limit.coupling hp)
    x.distant.nonneg
  refine he.trans ?_
  rw [mul_assoc (β^4*H),mul_assoc (β^4)]
  refine le_trans (add_le_add ?_ ?_) (x.sum_le (i := 3) (j := 3) (by norm_num) (by norm_num) hu)
  · have h₀ := le_mul_of_one_le_left hv hi
    exact hg.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₀ hw) (pow_nonneg hp 3)))
  rw [mul_assoc (β^3)]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ht x.height) (pow_nonneg hp 3)

theorem displacement :
    d^power ε ≤ β^2 * (depth c)^(1+10*(8*ε)) := by
  have hc : 1 ≤ depth c := le_add_of_nonneg_right (norm_nonneg _)
  have hd : d ≤ β*depth c := by
    rw [x.scale]
    exact max_le (le_mul_of_one_le_right x.cost.le hc)
      (le_mul_of_one_le_left (zero_le_one.trans hc) x.limit.unit)
  refine (rpow_le_rpow x.pos.le hd (zero_le_one.trans x.limit.exponent.1)).trans ?_
  rw [mul_rpow x.cost.le (zero_le_one.trans hc),← rpow_natCast]
  refine mul_le_mul (rpow_le_rpow_of_exponent_le x.limit.unit ?_)
    (rpow_le_rpow_of_exponent_le hc ?_) (rpow_nonneg (zero_le_one.trans hc) _)
      (rpow_nonneg x.cost.le _)
  · push_cast
    linarith only [x.limit.exponent.2]
  unfold power
  linarith only [x.excess.small.1]

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
