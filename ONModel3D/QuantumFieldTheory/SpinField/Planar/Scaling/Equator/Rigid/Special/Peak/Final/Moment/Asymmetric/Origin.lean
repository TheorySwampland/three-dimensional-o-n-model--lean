module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Centered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At the origin the localized scalar can be paid on the full
separated wall with its own displacement power. -/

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

theorem Hpos : 0 ≤ H := x.fee_pos.le

theorem local_rate : β^4*H*price ε d ≥ β*H ∨ d = depth c := by
  rcases x.branch with hd|hd
  · exact Or.inl ((le_mul_of_one_le_right (mul_nonneg x.cost.le x.Hpos)
      (x.small_loss hd)).trans_eq (by ring))
  exact Or.inr hd

theorem origin_price : Paid (F.region 0 (R/10^7)) (F.site f)
    (leg F a u 0 f ω) (β^4*H*price ε d) := by
  rcases x.local_rate with hl|hd
  · exact (x.charged.here.extend (F.region_mono 0
      (by linarith only [x.sizeR]))).mono hl
  have hi := x.toStage.paid (by linarith only [x.wideScale] : 10^8 ≤ d) (x.long.trans x.exteriorWidth)
    (x.limit.observer.trans (rpow_le_rpow x.cost.le x.low x.excess.small.1.le)) x.source 0
  have he := (x.restored hd).apply hi
  refine (he.extend (F.region_mono 0 (div_le_div_of_nonneg_right x.long (by norm_num)))).mono ?_
  have hp := mul_nonneg x.cost.le x.Hpos
  have h₀ := mul_le_of_le_one_right x.depth_price.le x.compensation
  have h₁ := mul_le_mul_of_nonneg_left h₀ hp
  have h₂ := x.limit.mask.trans (le_mul_of_one_le_right x.cost.le x.height)
  have h₃ : 2*β ≤ β^4 := by
    have hh := pow_le_pow_right₀ x.limit.unit (by norm_num : 2 ≤ (4:ℕ))
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right (by linarith only [x.limit.large] : 2 ≤ β) x.cost.le] : 2*β ≤ β^2) hh
  exact (add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ x.depth_price.le)).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₃ x.Hpos) x.depth_price.le))

theorem mean_bound :
    |F.mean f (leg F a u 0 f ω)| ≤ β^4*H*price ε d :=
  Frame.paid_mean S.P.free x.fine.1 x.source.toCompactSource x.source.nonneg x.origin_price

theorem pair_error :
    |cov F f (leg F a u 0 f ω) (leg F a v z f ω) -
      cov F f (leg F a u 0 f ω) (masked F a R z f)| ≤
      β^6*H^2*price ε d*result ε R := by
  have he : |cov F f (leg F a u 0 f ω) (leg F a v z f ω - masked F a R z f)| ≤
      S.D*(β^4*H*price ε d)*(β*H*result ε R) := x.pair.cov x.origin_price x.distant
  have hi := (x.distant.apply x.farMask).bounded
  rw [Source.Insertion.cov_comm,Source.Cloud.cov_sub
    (Frame.covered_weight x.fine.1 x.source.toCompactSource)
    hi x.farMask.bounded x.origin_price.bounded,Source.Insertion.cov_comm,
    Source.Insertion.cov_comm _ _ (masked F a R z f)] at he
  exact he.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right x.limit.coupling x.origin_price.nonneg)
      x.distant.nonneg).trans_eq (by ring))

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
