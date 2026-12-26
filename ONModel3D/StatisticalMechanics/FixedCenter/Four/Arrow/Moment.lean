module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow.Scale
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow.Fiber

/-! Moments for individual arrows, total edge counts and signed edge
currents at an arbitrary tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow

open Finset PhaseDiagram
open Five.Angular (Flow atom Z F mass)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V} {J t : E → ℝ}

omit [Fintype E] in
theorem abs_net_le_total (m : Flow E) (e : E) :
    |(net m e : ℝ)| ≤ total m e := by
  simp only [net, total, XY.Current.count, Int.cast_sub, Int.cast_natCast, Nat.cast_add]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _)])

theorem moment_mul {f g : Flow E → ℝ}
    (hf : moment u v J t (fun m => f m ^ 2)) (hg : moment u v J t (fun m => g m ^ 2)) :
    moment u v J t (fun m => f m * g m) := by
  refine (hf.add hg).mono fun m => ?_
  rw [abs_mul, abs_of_nonneg (add_nonneg (sq_nonneg (f m)) (sq_nonneg (g m)))]
  nlinarith only [sq_nonneg (|f m| - |g m|), sq_abs (f m), sq_abs (g m), sq_nonneg (f m),
    sq_nonneg (g m)]

theorem moment_const (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (c : ℝ) :
    moment u v J t (fun _ => c) := ((hasSum_law u v hJ t).mul_right c).summable

theorem avg_const (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (c : ℝ) :
    avg u v J t (fun _ => c) = c := by
  simpa only [avg, one_mul] using ((hasSum_law u v hJ t).mul_right c).tsum_eq

theorem moment_total (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (e : E) :
    moment u v J t (fun m => total m e) := by
  refine (moment_exp_total u v hJ t e 1).mono fun m => ?_
  rw [one_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (Nat.cast_nonneg _)]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

theorem moment_total_sq (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (e : E) :
    moment u v J t (fun m => (total m e : ℝ)^2) := by
  refine (moment_exp_total u v hJ t e 2).mono fun m => ?_
  rw [abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _), two_mul, Real.exp_add, ← sq]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _)
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _

theorem moment_arrow (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (a : E × Bool) :
    moment u v J t (fun m => m a) := by
  refine (moment_total u v hJ t a.1).mono fun m => ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (le_total m a)

theorem moment_arrow_sq (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (a : E × Bool) :
    moment u v J t (fun m => (m a : ℝ)^2) := by
  refine (moment_total_sq u v hJ t a.1).mono fun m => ?_
  rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (le_total m a)) _

theorem moment_net (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (e : E) :
    moment u v J t (fun m => net m e) := by
  refine (moment_total u v hJ t e).mono fun m => ?_
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (total m e))]
  exact abs_net_le_total m e

theorem moment_net_sq (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (e : E) :
    moment u v J t (fun m => (net m e : ℝ)^2) := by
  refine (moment_total_sq u v hJ t e).mono fun m => ?_
  rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_net_le_total m e) _

theorem moment_exp_arrow (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ)
    (a : E × Bool) (w : ℝ) :
    moment u v J t (fun m => Real.exp (w * m a)) := by
  refine (moment_exp_total u v hJ t a.1 |w|).mono fun m => ?_
  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact mul_le_mul (le_abs_self _) (Nat.cast_le.mpr (le_total m a)) (Nat.cast_nonneg _)
    (abs_nonneg _)

theorem mean_nonneg (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (e : E) :
    0 ≤ mean u v J t e :=
  tsum_nonneg fun _ => mul_nonneg (law_nonneg u v hJ t _) (Nat.cast_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow
end
