module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Past.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Row.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Row.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Row.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Row.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The nine sums for a single visit share a threshold fixed before
choosing the parent, the stopped labels or the Gaussian table, in
every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Row

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Row

variable {β : ℝ}

open Finset Scale
open Grid (separation)
open NonGaussian.Threshold (axial axial_nonneg)
open Trial.Magnetic (Tag)

variable {ν : State} {R : ℕ} {N U P E F γ K X Z : ℝ} {t : Grid β ν R N} {W : Finset Site}
    {D : Finset White.Tag} {b : ↥D → Trial.Magnetic.Tag}

theorem estimates (a : Bridge.Calibration β ν E F γ) (hK : 0 < K) (hk : ∀ d, 1 ≤ d → d ≤ R → SquareAt ν K d)
    (p : t.Prepared U P) (q : t.Visit W)
    (hp : Z/X ≤ U * whitePrice ν t.α R t.r)
    (h : Row.Table (t.extent q.i) q.T D X Z b) (hne : ∀ e, b e ≠ q.trial) :
    Estimates ν q.interior q.trial D b
      (selected ν E (t.reopen q.i) (t.length q.i / 16) q.trial)
      N t.α (step t.J) (cost E t.C K) := by
  have hd : 1 ≤ t.extent q.i :=
    radius_pos t.resolution.inner t.size.one (Grid.Past.height_nonneg t _)
  have hsq := hk _ hd ((extent_le t q.active).trans_eq (outer_radius t.resolution.inner t.ratio))
  have hn := t.size.base
  have hc := t.resolution.growth.constant_pos
  let u := Z/X * (t.extent q.i:ℝ)^3 * NonGaussian.Threshold.axial ν (t.extent q.i)
  have hu : 0 ≤ u := mul_nonneg (mul_nonneg h.nonneg (by positivity)) (Row.axial_nonneg a.free _)
  have hv : u ≤ N^(-(margin t.α/512)) :=
    (p.white_extent q.active hp).trans (slower t)
  have hw : K * u ≤ cost E t.C K * N^(-(margin t.α/512)) :=
    mul_le_mul (cost_K ..) hv hu (hK.le.trans (cost_K ..))
  have h₁ : u ≤ 1 := hv.trans (Real.rpow_le_one_of_one_le_of_nonpos t.size.one
    (neg_nonpos.mpr (div_nonneg (margin_pos t.stop.pos).le (by norm_num))))
  constructor
  · exact (old q.active q.recorded).trans (mul_le_mul (cost_pair ..) (fees p q).2
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      ((sq_nonneg _).trans (cost_pair ..)))
  · exact old_mean_rate p q E K
  · have hl := t.reopen_pos q.space q.i
    let g := NonGaussian.Threshold.axial ν (t.reopen q.i)
    have hg : 0 ≤ g := Row.axial_nonneg a.free _
    refine (h.means _ (show 0 ≤ E^2*t.C*g by positivity) ?_).trans ?_
    · intro e
      rw [selected,ite_eq_right (hne e)]
      exact (mean_square t.resolution.growth E hl (reopen_le t q.active) _).trans_eq (by unfold g; ring)
    rw [mul_left_comm]
    exact mul_le_mul (cost_white ..) ((p.white_wall q.active hp).trans (slower t))
      (mul_nonneg (mul_nonneg h.nonneg (by positivity)) hg)
      ((by positivity : 0 ≤ E^2*t.C).trans (cost_white ..))
  · exact (hsq.mixed h hK.le q.interior).trans
      ((mul_le_of_le_one_right (mul_nonneg hK.le hu) (old_weight p q)).trans hw)
  · have he : u^2 ≤ u := by rw [sq]; exact mul_le_of_le_one_right hu h₁
    exact (hsq.block h hK.le).trans ((mul_le_mul_of_nonneg_left he hK.le).trans hw)
  · exact (trial q.active q.recorded).trans (mul_le_mul (cost_pair ..) (fees p q).1
      (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Row.axial_nonneg a.free _))
      ((sq_nonneg _).trans (cost_pair ..)))
  · exact (hsq.cross h hK.le q.trial).trans
      ((mul_le_of_le_one_right (mul_nonneg hK.le hu) (t.trial_extent q.i)).trans hw)
  · intro j hj
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (cost_diagonal ..) (by positivity))
    rw [← omega_square t]
    rcases mem_insert.mp hj with rfl|hj
    · exact diagonal t q.ω q.b q.i q.active
    exact old_diagonal q.recorded hj
  · exact (trial_mean q E).trans (mul_le_mul_of_nonneg_right (cost_trial ..) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Row
end
