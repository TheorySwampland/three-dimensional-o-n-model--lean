module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reassemble the connected covariance and undo the common scalar
normalization exactly. -/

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

theorem normalized :
    |cov F f (leg F a u 0 f ω) (leg F a v z f ω) - basic F z a| ≤
      β^11*H^2*price ε d*result ε R := by
  have hp := mul_nonneg x.depth_price.le x.result_pos.le
  have hh := mul_nonneg (sq_nonneg H) hp
  have he := mul_le_mul x.mean_bound x.single (abs_nonneg _) x.origin_price.nonneg
  have hv : H ≤ H^2 := by simpa using pow_le_pow_right₀ x.height (show 1 ≤ (2:ℕ) by norm_num)
  have hm := mul_le_mul_of_nonneg_right hv hp
  rw [mul_assoc (β^11*H^2),mul_assoc (β^11)]
  refine (abs_sub_le _ (cov F f (leg F a u 0 f ω) (masked F a R z f)) _).trans
    ((add_le_add (x.pair_error.trans_eq ?_) ?_).trans
      (x.sum_le (i := 6) (j := 10) (by norm_num) (by norm_num) hh))
  · ring
  rw [cov,sub_right_comm]
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  refine le_trans (add_le_add ?_ ?_) (x.sum_le (i := 9) (j := 8)
    (by norm_num) (by norm_num) hh)
  · exact x.product.trans ((le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hm (pow_nonneg x.cost.le 9)))
  exact he.trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left hm (pow_nonneg x.cost.le 8)))

theorem actual_pair :
    |F.pair u v z f ω - Asymmetric.vacuum F z| ≤
      β^11*a^2*H^2*price ε d*result ε R := by
  have he := x.normalized
  have ha := x.slice.size
  rw [← Source.Cloud.pair_leg,show basic F z a =
      Asymmetric.vacuum F z/a^2 from (eq_div_iff (by positivity : a^2 ≠ 0)).mpr
        ((mul_comm ..).trans (basic_eq F z ha)),
    ← sub_div,abs_div,abs_of_pos (by positivity : 0 < a^2),div_le_iff₀ (by positivity : 0 < a^2)]
    at he
  exact he.trans_eq (by ring)

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
