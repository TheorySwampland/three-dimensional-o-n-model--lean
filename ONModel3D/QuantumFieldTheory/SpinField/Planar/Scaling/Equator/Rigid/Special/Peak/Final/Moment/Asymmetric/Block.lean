module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Split
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! All initial comparisons are made at the same physical wall. A
common factor bounds the core prediction and the relative size of the
remaining field. -/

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

def firstField (F : Frame) (z : Site) (B R : ℝ) (f : Point 2 → ℝ) :=
  F.removed B 0 (field F R z f)

structure Block (F : Frame) (z : Site) (f g : Point 2 → ℝ) (X Y : Observable)
    (M B R P C p K W V J H : ℝ) : Prop extends Reach F z f Y M B R P C p K W where
  cost : 1 ≤ K
  unit : 1 ≤ W
  length : 10^6 ≤ exp F.t
  valid : H ∈ Ioc (0:ℝ) 1
  light : Light B H f
  enclosed : Enclosed F B z R f X V
  full : F.mass f ≤ J
  core : PositiveSource g M
  mass : F.mass g ≤ J
  ratio : |F.mass g - J| ≤ H*J
  scalar : IsScalarProbe X
  support : DependsOn X (box (Center.screen F B) : Set Site)
  price : prediction X (Center.screen F B) ≤ V
  joint : DependsOn (X*reduced F.ν (F.weight g)) (box (Center.screen F B) : Set Site)
  predicted : prediction (X*reduced F.ν (F.weight g)) (Center.screen F B) ≤ V*H*J
  covers : F.CoversField g (box (Center.screen F B-1))
  paid : Paid (box (Center.screen F B-1)) (F.site g)
    (X*(F.weight (firstField F z B R f-g)-1)) (V*H)

namespace Block

variable (h : Block F z f g X Y M B R P C p K W V J H)
include h

theorem other :
    IsScalarProbe (shift z Y) :=
  shift_scalar _ ⟨h.large.remote.reading.bounded,⟨_,h.large.remote.reading.support⟩,
    h.large.remote.invariant⟩

theorem first_bound (hx : IsBoundedObservable Z) (hs : DependsOn Z (box (Center.screen F B) : Set Site))
    (hp : prediction Z (Center.screen F B) ≤ V*H*J) :
    |Gap.pairing F.ν Z (shift z Y)| ≤ K*V*J*H*P*(R/B)^(-p) := by
  have hk := zero_lt_one.trans_le h.cost
  have hr := zero_lt_one.trans_le (h.unit.trans h.far)
  have hP := (prediction_nonneg ..).trans h.large.price
  exact (h.toReach.first hx hs).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hk.le) hP)
      (by positivity : 0 ≤ (R/B)^(-p))).trans_eq (by ring))

theorem initial :
    |signal F (field F R z f) X Y z B - Source.Expansion.raw F g (X*shift z Y)| ≤
      K*V*J*H*P*(R/B)^(-p) := by
  have hw := Frame.covered_weight h.large.smooth.1 h.core.toCompactSource
  have he : Center.Window F B :=
    ⟨h.length,h.large.unit,h.large.smooth⟩
  have hm := h.large.positive.blank F (hole R) z
  unfold signal field
  rw [residual h.large.smooth.1 h.core.toCompactSource
    (hm.toCompactSource.removed F B 0) h.scalar.bounded h.other.bounded]
  refine h.first_bound (h.paid.bounded.mul hw) ?_
    (Center.paid_wall h.free h.large.smooth.1 h.core h.covers
      (by have := he.positive; omega) (Finset.Subset.refl _) h.paid h.mass)
  have hi := Finset.coe_subset.mpr (Cut.box_subset (Nat.sub_le (Center.screen F B) 1))
  exact fun _ _ ht => congrArg₂ (· * ·) (h.paid.support.mono hi ht)
    ((h.covers.weight_support h.large.smooth.1 h.core.integrable).mono hi ht)

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
