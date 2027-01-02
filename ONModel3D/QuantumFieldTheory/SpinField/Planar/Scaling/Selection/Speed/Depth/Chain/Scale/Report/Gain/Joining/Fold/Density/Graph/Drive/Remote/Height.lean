module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Drive.Remote.Scene
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Height
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Each new annulus costs only one additional logarithmic step. The initial expenditure is the original hull height and cancels against the normalization of the output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Drive.Remote

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Sphere Hulled Weight)
open QFTInfra.Foundation (Point radius)
open Real (exp log)
open Time (extent Margin Enclosed Fits)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ}
    {p : Hulled} {j : ℕ} {y : Point 2} {δ : ℝ} {b : Bool}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2048

def outset (F : Frame κ) (N : Tuning κ) := log (F.period^N.hollow * F.ratio.val)

def surcharge (F : Frame κ) (N : Tuning κ) :=
  log 2 + (log 2 + outset F N + (N.fine+1) * log F.period)

theorem outset_nonneg (F : Frame κ) (N : Tuning κ) : 0 ≤ outset F N :=
  Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_pow₀ F.period_gt.le) F.ratio_ge)

theorem surcharge_nonneg (F : Frame κ) (N : Tuning κ) : 0 ≤ surcharge F N := by
  have hl := Real.log_nonneg one_le_two
  exact add_nonneg hl (add_nonneg (add_nonneg hl (outset_nonneg ..))
    (mul_nonneg (by positivity) (Real.log_pos F.period_gt).le))

theorem inside (F : Frame κ) (b : Bool) (p : Hulled) (j : ℕ) :
    Enclosed F (extent F p + j*log F.ratio.val) p.2.1 (scene b p j) := by
  have hr := Exterior.Charge.ring F (Time.fits_pad F p.1 p.2) j
  cases b
  · exact hr
  exact ((Time.enclosed_pad F p.1 p.2).mono (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg F.ratio_ge)))).join hr

theorem distance (hy : y ∈ region F N p j) :
    radius (y-p.2.1) ≤ exp (outset F N + (extent F p + j*log F.ratio.val)) := by
  rw [outset,Real.exp_add,Real.exp_log (mul_pos (pow_pos F.period_pos _) F.ratio.property),
    Real.exp_add,Real.exp_natCast_mul,Real.exp_log F.ratio.property]
  refine hy.2.le.trans ?_
  rw [Nat.add_zero,pow_succ]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Time.pad_high F p.1 p.2)
      (pow_pos F.period_pos _).le) (mul_pos (pow_pos F.ratio.property _) F.ratio.property).le) ?_
  unfold extent
  exact le_of_eq (by ring)

theorem height_bound (b : Bool) (hy : y ∈ region F N p j) :
    extent F (hull F N b p j y) ≤ surcharge F N + extent F p + j*log F.ratio.val := by
  let R := outset F N + (extent F p + j*log F.ratio.val)
  let S := log 2 + R + (N.fine+1) * log F.period
  have hr : Enclosed F R p.2.1 (scene b p j) :=
    (inside F b p j).mono (le_add_of_nonneg_left (outset_nonneg ..))
  have hz : 0 ≤ R := add_nonneg (outset_nonneg ..)
    (add_nonneg (Time.height_nonneg ..) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg F.ratio_ge)))
  have hg := hr.boxed.distance hz (distance hy)
  have hi : Fits S (hull F N b p j y).2 := by
    change |log (F.period^(F.octave (Flow.clearance (scene b p j) y) - (N.fine:ℤ)))| ≤ _
    rw [Real.log_zpow,abs_mul,abs_of_pos (Real.log_pos F.period_gt)]
    exact (Time.octave_cost F N.fine _).trans (add_le_add hg le_rfl)
  have hu : R ≤ S :=
    (le_add_of_nonneg_left (Real.log_nonneg one_le_two)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.log_pos F.period_gt).le))
  have hd : radius (p.2.1-y) ≤ exp S := by
    rw [← Volume.dist_center,dist_comm,Volume.dist_center]
    exact (distance hy).trans (Real.exp_le_exp.mpr hu)
  have hs : Enclosed F S p.2.1 (Flow.Room.seed (hull F N b p j y).2) :=
    fun _ => ⟨hd,hi.bounds⟩
  refine (((hr.mono hu).join hs).bound hi.nonneg).trans_eq ?_
  unfold S R surcharge
  ring

theorem expense_bound (b : Bool) (h : Margin F δ) (hy : y ∈ region F N p j) :
    exp (-(δ * extent F p)) * exp (δ * extent F (hull F N b p j y)) ≤
      exp (δ * surcharge F N) * (3/2)^j := by
  rw [show (3/2:ℝ)^j = exp (j * log (3/2)) by
    rw [Real.exp_natCast_mul,Real.exp_log (by norm_num : (0:ℝ)<3/2)],
    ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (height_bound b hy) h.pos.le,
    mul_le_mul_of_nonneg_left h.shell (Nat.cast_nonneg j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Drive.Remote
end
