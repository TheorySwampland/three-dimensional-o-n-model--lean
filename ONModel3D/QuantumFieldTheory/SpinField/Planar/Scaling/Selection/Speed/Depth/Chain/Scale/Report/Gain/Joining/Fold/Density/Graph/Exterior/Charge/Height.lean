module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.RegionSum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Cap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The height of a remote placement increases by at most one long step per shell. This estimate keeps the same discount for a template and the empty sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Sphere Hulled)
open QFTInfra.Foundation (Point radius)
open Real (exp log)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ}
    {c : Option (Fin F.ends.count)} {j : ℕ} {y : Point 2} {δ : ℝ}
open Time (Fits Enclosed Margin extent height)

def allowance (F : Frame κ) (N : Tuning κ) :=
  log (F.period^N.hollow * F.ratio.val^2) +
    ∑ i : Fin F.ends.count, Time.coreHeight F i Frame.unit

theorem allowance_lower (F : Frame κ) (N : Tuning κ) :
    log (F.period^N.hollow * F.ratio.val^2) ≤ allowance F N :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Time.height_nonneg ..)

theorem allowance_nonneg (F : Frame κ) (N : Tuning κ) : 0 ≤ allowance F N :=
  (Real.log_nonneg (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ F.period_gt.le) (one_le_pow₀ F.ratio_ge))).trans (allowance_lower F N)

theorem ring (F : Frame κ) {q : Sphere} {R : ℝ} (hq : Fits R q) (n : ℕ) :
    Enclosed F (R+n*log F.ratio.val) q.1 (Flow.ring q n) := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    intro i
    have hr := F.ratio.property
    have hl : R ≤ R+((n+1:ℕ):ℝ)*log F.ratio.val :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg F.ratio_ge))
    refine ⟨(Flow.Room.radial_zero q.1).le.trans (Real.exp_pos _).le,
      (hq.mono hl).bounds.1,?_⟩
    change q.2.val*F.ratio.val^n ≤ _
    rw [Real.exp_add,Real.exp_natCast_mul,Real.exp_log hr]
    exact mul_le_mul hq.bounds.2 (pow_le_pow_right₀ F.ratio_ge (Nat.le_succ n))
      (pow_pos hr _).le (Real.exp_pos _).le

theorem inside (F : Frame κ) (N : Tuning κ) (c : Option (Fin F.ends.count)) (j : ℕ) :
    Enclosed F (allowance F N + j*log F.ratio.val) 0 (scene F c Frame.unit j) := by
  cases c with
  | none =>
    exact ring F (q := Frame.unit)
      (show Fits (allowance F N) Frame.unit by
        change |log 1| ≤ _
        rw [Real.log_one,abs_zero]
        exact allowance_nonneg ..) j
  | some i =>
    let v := (F.ends.inner i).at F.ends.unit Frame.unit
    let q := Flow.resize F.ratio Frame.unit
    have hp : height F (Flow.pad v q) ≤ allowance F N :=
      (Finset.single_le_sum (f := fun i => Time.coreHeight F i Frame.unit)
        (fun i _ => Time.height_nonneg ..) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (Real.log_nonneg (one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ F.period_gt.le) (one_le_pow₀ F.ratio_ge))))
    exact ((Time.enclosed_pad F v q).mono
      (hp.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg F.ratio_ge))))).join (ring F ((Time.fits_pad F v q).mono hp) j)

theorem distance (hy : y ∈ region F N c j) :
    radius (y-0) ≤ exp (allowance F N + j*log F.ratio.val) := by
  have hi : index c j + 1 ≤ j + 2 := by cases c <;> simp [index]
  have he := mul_pos (pow_pos F.period_pos N.hollow) (pow_pos F.ratio.property 2)
  rw [sub_zero]
  refine (outside hy).2.le.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ F.ratio_ge hi) (pow_pos F.period_pos N.hollow).le).trans ?_)
  refine le_trans ?_ (Real.exp_le_exp.mpr (add_le_add (allowance_lower F N) le_rfl))
  rw [Real.exp_add,Real.exp_log he,Real.exp_natCast_mul,Real.exp_log F.ratio.property,pow_add]
  exact le_of_eq (by ring)

def offset (F : Frame κ) (N : Tuning κ) :=
  log 2 + allowance F N + (N.fine+1) * log F.period

theorem height_bound (hy : y ∈ region F N c j) :
    extent F (hull F N c j y) ≤ log 2 + offset F N + j*log F.ratio.val := by
  have hr := inside F N c j
  have hz := add_nonneg (allowance_nonneg F N)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (Real.log_nonneg F.ratio_ge))
  have hg := hr.boxed.distance hz (distance hy)
  have hi : Fits (offset F N+j*log F.ratio.val) (hull F N c j y).2 := by
    change |log (F.period^(F.octave (Flow.clearance (scene F c Frame.unit j) y) -
      (N.fine:ℤ)))| ≤ _
    rw [Real.log_zpow,abs_mul,abs_of_pos (Real.log_pos F.period_gt)]
    refine (Time.octave_cost F N.fine _).trans ?_
    unfold offset
    linarith only [hg]
  have hu : allowance F N ≤ offset F N :=
    (le_add_of_nonneg_left (Real.log_nonneg one_le_two)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.log_pos F.period_gt).le))
  have hd : radius (0-y) ≤ exp (offset F N+j*log F.ratio.val) := by
    rw [← Volume.dist_center,dist_comm,Volume.dist_center]
    exact (distance hy).trans (Real.exp_le_exp.mpr (add_le_add hu le_rfl))
  have hs : Enclosed F (offset F N+j*log F.ratio.val) 0
      (Flow.Room.seed (hull F N c j y).2) := fun _ => ⟨hd,hi.bounds⟩
  rw [add_assoc]
  exact ((hr.mono (add_le_add hu le_rfl)).join hs).bound hi.nonneg

theorem expense_bound (hd : Margin F δ) (hy : y ∈ region F N c j) :
    exp (δ * extent F (hull F N c j y)) ≤ exp (δ * (log 2 + offset F N)) * (3/2)^j := by
  rw [show (3/2:ℝ)^j = exp (j * log (3/2)) by
    rw [Real.exp_natCast_mul,Real.exp_log (by norm_num : (0:ℝ)<3/2)],
    ← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (height_bound hy) hd.pos.le,
    mul_le_mul_of_nonneg_left hd.shell (Nat.cast_nonneg j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
