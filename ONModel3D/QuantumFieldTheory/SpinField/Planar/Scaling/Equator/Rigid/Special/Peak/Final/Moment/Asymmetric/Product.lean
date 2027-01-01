module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Origin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At small displacement subtract the vacuum by the triangle
inequality. At large displacement subtract it inside the transfer. -/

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

theorem sum_le {b : ℝ} {i j n : ℕ} (hi : i+1 ≤ n) (hj : j+1 ≤ n) (hb : 0 ≤ b) :
    β^i*b+β^j*b ≤ β^n*b := by
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hb
  have he : 2 ≤ β := by linarith only [x.limit.large]
  have hi' := pow_le_pow_right₀ x.limit.unit hi
  have hj' := pow_le_pow_right₀ x.limit.unit hj
  rw [pow_succ] at hi' hj'
  linarith only [hi',hj',mul_le_mul_of_nonneg_left he (pow_nonneg x.cost.le i),
    mul_le_mul_of_nonneg_left he (pow_nonneg x.cost.le j)]

theorem product :
    |F.mean f (leg F a u 0 f ω * masked F a R z f) - basic F z a| ≤
      β^9*H*price ε d*result ε R := by
  have hv := mul_nonneg x.depth_price.le x.result_pos.le
  have hm := mul_nonneg x.Hpos hv
  have hh := le_mul_of_one_le_left hv x.height
  rw [mul_assoc (β^9*H),mul_assoc (β^9)]
  rcases x.branch with hd|hd
  · refine (abs_sub ..).trans ?_
    have hi := x.plain hd x.charged
    have hb := x.vacuum hd
    refine le_trans ?_ (x.sum_le (i := 8) (j := 4) (by norm_num) (by norm_num) hm)
    exact add_le_add (hi.trans ((le_mul_of_one_le_right
      (show 0 ≤ β^4*(β*H)*result ε R by
        have := x.cost
        have := x.fee_pos
        have := x.result_pos
        positivity) (x.small_loss hd)).trans_eq (by ring)))
        (hb.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh (pow_nonneg x.cost.le 4)))
  refine (abs_sub_le _ (F.mean f (masked F a d 0 f*masked F a R z f)) _).trans ?_
  refine le_trans ?_ (x.sum_le (i := 3) (j := 4) (by norm_num) (by norm_num) hm)
  refine add_le_add ((x.local_error hd).trans_eq (by ring)) ((x.comparison hd).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (pow_nonneg x.cost.le 4)

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
