module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Estimate.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Dual
import Mathlib.Tactic.Ring

/-! Pass from the uncut field difference to the two genuinely different insertion radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Estimate

open Finset Filter Reference
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Reverse (Test normAt normAt_nonneg normAt_mono normAt_power normAt_bound lift Cost)
open Evaluation (moment covariance)
open Meet.Taylor (table)
open Meet.Reading (Hilbert positive)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hq : ∀ L x, 0 < entries q L x}
    {k j n r s u v a b : ℕ} {U V F G : Reverse.Row A s}
    {f g h : Test A n} {hn : n ≤ s} {δ D E : ℝ}
open Actual.Ancestor
open Center (observe)
open Posterior (test test_norm)
open Real (exp)
open scoped ENNReal

variable {X Y : Hilbert q} {d e c : ℝ}

theorem triangle (q : Letters A) (hk : 1 ≤ k) (f g h : Test A n) :
    normAt q k (f-h) ≤ normAt q k (f-g) + normAt q k (g-h) := by
  have : Fact (1 ≤ (k:ℝ≥0∞)) := ⟨by exact_mod_cast hk⟩
  rw [← test_norm,← test_norm,← test_norm,map_sub,map_sub,map_sub]
  simpa only [dist_eq_norm] using dist_triangle (test q k n f) (test q k n g) (test q k n h)

theorem commute (q : Letters A) (hk : 1 ≤ k) (f g : Test A n) :
    normAt q k (f-g) = normAt q k (g-f) := by
  have : Fact (1 ≤ (k:ℝ≥0∞)) := ⟨by exact_mod_cast hk⟩
  rw [← test_norm,← test_norm,map_sub,map_sub,norm_sub_rev]

theorem absolute (hq : ∀ L x, 0 < entries q L x)
    (hk : 1 ≤ k) (hd : 0 < d) (h : Source.Bound q k d D X) (n : ℕ) :
    normAt q k (observe hq n X) ≤ D :=
  (normAt_mono q (by omega : k ≤ 2*k) _).trans
    (Cell.observe_bound hq (by omega) (Cell.field_bound hk hd h) n)

theorem projection (hq : ∀ L x, 0 < entries q L x)
    (hk : 1 ≤ k) (hd : 0 < d) (he : 0 < e) (hc : 0 < c)
    (hU : Source.Bound q k d 1 X) (hV : Source.Bound q k e 1 Y)
    (h : Source.Bound q k c δ (X-Y)) (hu : u ≤ n) (hv : v ≤ n)
    (ha : 2*Source.factor d*exp (-(d/2*u)) ≤ δ)
    (hb : 2*Source.factor e*exp (-(e/2*v)) ≤ δ) :
    normAt q k (lift hu (observe hq u X) - lift hv (observe hq v Y)) ≤ 3*δ := by
  have h₁ := Insert.observe_tail hq hk hd hU hu
  have h₂ := Insert.observe_tail hq hk he hV hv
  rw [mul_one] at h₁ h₂
  have h₃ := absolute hq hk hc h n
  rw [map_sub] at h₃
  refine (triangle q hk _ (observe hq n X) _).trans ?_
  rw [commute q hk _ (observe hq n X)]
  have hk' : k ≤ 2*k := by omega
  refine (add_le_add ((normAt_mono q hk' _).trans (h₁.trans ha))
    ((triangle q hk _ (observe hq n Y) _).trans
      (add_le_add h₃ ((normAt_mono q hk' _).trans (h₂.trans hb))))).trans_eq ?_
  ring

theorem observed (hR : Rows q k δ U V hn)
    (hq : ∀ L x, 0 < entries q L x) (hk : 1 ≤ k) (hp : 0 ≤ δ) (hl : δ ≤ 1)
    (hd : 0 < d) (he : 0 < e) (hc : 0 < c)
    (hU : Source.Bound q k d 1 X) (hV : Source.Bound q k e 1 Y)
    (h : Source.Bound q k c δ (X-Y)) (hu : u ≤ n) (hv : v ≤ n)
    (ha : 2*Source.factor d*exp (-(d/2*u)) ≤ δ)
    (hb : 2*Source.factor e*exp (-(e/2*v)) ≤ δ) (hf : ∀ y, |f y| ≤ 1) :
    |covariance U hn f (lift hu (observe hq u X)) -
      covariance V hn f (lift hv (observe hq v Y))| ≤ 24*δ := by
  refine hR.covariance hq hk hp hl hf (projection hq hk hd he hc hU hV h hu hv ha hb) ?_
  rw [Reverse.normAt_lift]
  exact absolute hq hk he hV _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Estimate
end
