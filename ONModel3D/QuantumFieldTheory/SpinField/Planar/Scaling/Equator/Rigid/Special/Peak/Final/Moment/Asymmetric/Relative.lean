module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Subtract the no-source pair with the actual partition factor.
The relative change of that factor is charged only on the compact core. -/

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

namespace Block
variable (h : Block F z f g X Y M B R P C p K W V J H)
include h

theorem joint_bound :
    |Source.Expansion.raw F g (X*shift z Y) - F.mass g * Gap.pairing F.ν X (shift z Y)| ≤
      K*V*J*H*P*(R/B)^(-p) := by
  rw [split h.free h.large.smooth.1 h.scalar h.other h.core.toCompactSource]
  exact h.first_bound (h.scalar.bounded.mul
    (reduced_bounded _ (Frame.covered_weight h.large.smooth.1 h.core.toCompactSource)))
    h.joint h.predicted

theorem vacuum_bound :
    |F.mass g * Gap.pairing F.ν X (shift z Y) - J * Gap.pairing F.ν X (shift z Y)| ≤
      K*V*J*H*P*(R/B)^(-p) := by
  rw [← sub_mul,abs_mul]
  have hk := zero_lt_one.trans_le h.cost
  have hr := zero_lt_one.trans_le (h.unit.trans h.far)
  have hP := (prediction_nonneg ..).trans h.large.price
  have hv := (h.toReach.first h.scalar.bounded h.support).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.price hk.le) hP) (by positivity))
  exact (mul_le_mul h.ratio hv (abs_nonneg _) ((abs_nonneg _).trans h.ratio)).trans_eq (by ring)

theorem relative :
    |Source.Expansion.raw F (field F R z f) (X*shift z Y) / J - Gap.pairing F.ν X (shift z Y)| ≤
      (C+3)*K*V*H*P*(R/B)^(-p) := by
  have hj := zero_lt_one.trans_le
    ((Frame.mass_one h.free h.large.smooth.1 h.core.toCompactSource h.core.nonneg).trans h.mass)
  rw [show ∀ x y : ℝ, x / J - y = (x - J*y)/J by intro x y; field_simp,
    abs_div,abs_of_pos hj,div_le_iff₀ hj]
  have hx := h.toReach.tail h.enclosed h.valid h.light h.full
  refine (abs_sub_le _ (signal F (field F R z f) X Y z B) _).trans ?_
  refine (add_le_add hx ((abs_sub_le _ (Source.Expansion.raw F g (X*shift z Y)) _).trans
    (add_le_add h.initial ((abs_sub_le _ (F.mass g * Gap.pairing F.ν X (shift z Y)) _).trans
      (add_le_add h.joint_bound h.vacuum_bound))))).trans_eq (by ring)

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
