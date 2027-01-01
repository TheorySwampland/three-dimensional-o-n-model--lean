module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Restore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the uncentered comparison at the common physical separation scale. The decay exponent is uniform in the amplitude of the tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated

open Filter Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Tail
open Price (Hole Paid)

variable {F : Frame} {X Y : Observable} {f g : Point 2 → ℝ}
    {z j : Site} {A B C D J K L M P R k u v w : ℝ}
open Stress.Fixed.Construction
open Gap.Infinity (reduced)
open Source.Tail.Outer (hole index)
variable {r : ℝ} {ν : Mesh.Grid.Law}
variable {a p α δ t E T U V H : ℝ}
open Asymmetric (vacuum)
open Source.Expansion renaming raw → rawValue
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Tail.Remove (Observer Watch)
open Source.Lattice (siteAt)
open Asymmetric (Decay)
variable {G : Primitive.Control} {S : Shell F.ν B G} {l q m σ : ℝ}
    {ω : Point 2 → ℝ} {c : Point 2}

def combined (T U D J K E L : ℝ) :=
  expense T U D J K + (E+1)*L*(L+2*U) + 1

theorem masked_power (hδ : 0 < δ) (hr : 1 ≤ r) :
    (a*r^(-3+2*δ))^2*r^(-(1+6*δ)) ≤ a^2*r^(-7-δ) := by
  have hp := zero_lt_one.trans_le hr
  rw [mul_pow,mul_assoc,← rpow_mul_natCast hp.le,← rpow_add hp]
  refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hr ?_) (sq_nonneg a)
  push_cast
  linarith only [hδ]

theorem amount {a b c X α β : ℝ} (hX : 1 ≤ X)
    (h₁ : |a-b| ≤ α*X^2) (h₂ : |b-c| ≤ β*X^C) (hC : 1 ≤ C) :
    |a-c| ≤ (α+β)*X^(C+2) := by
  have ha : 0 ≤ α := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h₁)
    (pow_pos (zero_lt_one.trans_le hX) _)
  have hb : 0 ≤ β := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h₂)
    (rpow_pos_of_pos (zero_lt_one.trans_le hX) _)
  rw [add_mul]
  refine (abs_sub_le _ b _).trans (add_le_add (h₁.trans ?_) (h₂.trans ?_))
  · rw [← rpow_natCast]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hX
      (by push_cast; linarith only [hC])) ha
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hX
    (by linarith only [hC])) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated
end
