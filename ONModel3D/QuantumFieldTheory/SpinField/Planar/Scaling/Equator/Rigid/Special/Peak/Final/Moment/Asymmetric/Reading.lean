module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Magnetic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The powers left by the connected scalar pair, the magnetic point
and the single scalar can be relaxed to one common exterior price. -/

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

theorem end_rate : result ε R ≤ R^(-4-8*(8*ε)) := by
  rw [result,price,← rpow_add x.posR]
  apply rpow_le_rpow_of_exponent_le x.far_large
  unfold power
  linarith only [x.excess.small.1]

theorem initial_rate : price ε d ≤ depth c^(-3+8*ε) := by
  have hc : 1 ≤ depth c := le_add_of_nonneg_right (norm_nonneg _)
  exact (rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hc) x.high
    (by linarith only [x.excess.small.2] : -3+2*ε ≤ 0)).trans
      (rpow_le_rpow_of_exponent_le hc (by linarith only [x.excess.small.1]))

theorem reading (hk : β^11 ≤ K*A^C) : Reading F z a u v f ω K A C H (depth c) R (8*ε) := by
  have hc : 1 ≤ depth c := le_add_of_nonneg_right (norm_nonneg _)
  have hp := x.cost
  have ha := x.slice.size
  have ht := x.fee_pos
  have hj := x.result_pos
  have hK := (pow_pos hp 11).trans_le hk
  have hi := zero_lt_one.trans_le hc
  have hr := x.posR
  have hd := x.depth_price
  have hw : 1 ≤ depth c^(1+10*(8*ε)) := one_le_rpow hc (by linarith only [x.excess.small.1])
  have he := x.end_rate
  refine ⟨x.actual_pair.trans ?_,x.point_estimate.trans ?_,x.true_one.trans ?_⟩
  · have hm := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk
      (sq_nonneg a)) (sq_nonneg H))
    exact mul_le_mul (mul_le_mul hm x.initial_rate hd.le (by positivity)) he hj.le (by positivity)
  · have hm := (pow_le_pow_right₀ x.limit.unit (by norm_num : 6 ≤ (11:ℕ))).trans hk
    refine mul_le_mul ?_ he hj.le (by positivity)
    refine (mul_le_mul_of_nonneg_left x.displacement (by positivity : 0 ≤ β^4*H)).trans ?_
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm ht.le) (zero_le_one.trans hw))
  have hm := (pow_le_pow_right₀ x.limit.unit (by norm_num : 5 ≤ (11:ℕ))).trans hk
  refine mul_le_mul ?_ he hj.le (by positivity)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm ha.le) ht.le).trans
    (le_mul_of_one_le_right (by positivity) hw)

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
