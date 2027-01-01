module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Response
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The large branch restores both openings, and the bounded branch
charges the vacuum product directly on the inner wall. -/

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

theorem vacuum (hd : d = β) :
    |basic F z a| ≤ β^4*price ε d*result ε R := by
  have hr := x.route x.source le_rfl
  have hp := x.observation
  have ht := hr.first hp.scalar.bounded hp.support
  have h₁ : h.K ≤ β := (le_mul_of_one_le_left (zero_le_one.trans h.K_pos)
    (by linarith only [h.cost] : 1 ≤ h.C+3)).trans x.limit.transfer
  have h₂ := mul_le_mul h₁ hp.price (prediction_nonneg ..) x.cost.le
  have hv := x.small_unit hd x.excess.transfer
  have hw := zero_lt_one.trans_le x.room
  have hh := x.price_pos
  refine ht.trans (le_trans (le_of_eq ?_) ((mul_le_mul h₂ hv
    (by positivity) (mul_nonneg x.cost.le x.depth_price.le)).trans_eq ?_))
  · unfold B₁
    ring
  ring

theorem near_observation :
    Observation F d (scalar F a) (β*price ε d) := by
  have he := x.observation
  have hi := le_mul_of_one_le_left x.depth_price.le x.limit.unit
  exact ⟨he.scalar,he.localSupport,he.support,he.localPrice.trans hi,he.price.trans hi⟩

theorem comparison (hd : d = depth c) :
    |F.mean f (masked F a d 0 f * masked F a R z f) - basic F z a| ≤
      β^4*price ε d*result ε R := by
  have hc := x.focus hd (x.source.blank F (hole d) 0)
    (Frame.blank_le x.source.nonneg F _ _) (x.intact hd)
  have hm := mul_le_mul x.limit.charge x.localMark.final (prediction_nonneg ..) x.cost.le
  have hg := hc.double x.near_observation x.bare h.rate x.localGuard (x.blank hd) hm
  exact hg.trans ((x.discounted (mul_nonneg x.cost.le x.depth_price.le)).trans_eq (by ring))

theorem local_error (hd : d = depth c) :
    |F.mean f (leg F a u 0 f ω*masked F a R z f) -
      F.mean f (masked F a d 0 f*masked F a R z f)| ≤
      β^3*H*price ε d*result ε R := by
  have h₂ := x.toStage.paid (by linarith only [x.wideScale] : 10^8 ≤ d) (x.long.trans x.exteriorWidth)
    (x.limit.observer.trans (rpow_le_rpow x.cost.le x.low x.excess.small.1.le)) x.source 0
  rw [← Source.Insertion.mean_sub (X := leg F a u 0 f ω*masked F a R z f)
    (Y := masked F a d 0 f*masked F a R z f) (Frame.covered_weight x.fine.1 x.source.toCompactSource)
    (x.charged.here.bounded.mul x.farMask.bounded) (h₂.bounded.mul x.farMask.bounded),← sub_mul]
  have he := x.enclosed hd
  rw [result,← mul_assoc (β*H)] at he
  have hg := x.compensated
    (mul_nonneg (mul_nonneg x.cost.le x.fee_pos.le) x.depth_price.le) he
  exact hg.trans_eq (by ring)

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
