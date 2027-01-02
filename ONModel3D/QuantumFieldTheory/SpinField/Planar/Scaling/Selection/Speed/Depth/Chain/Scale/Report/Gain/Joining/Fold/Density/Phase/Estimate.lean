module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Folded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Project.Matrix
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform comparison of the original and folded columns. The full column remains available for any exterior observation, while the period projection uses the same signed coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase

open Finset Network
open Relay.Era.Project (spreadCost spread_nonneg perturb)
open Lag.Axis (fee fee_nonneg)
open scoped Classical

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) {f g : κ → ℝ} {u v : ι → ℝ} {d e : ℝ}

structure Estimate (f : κ → ℝ) (u : ι → ℝ) (e : ℝ) : Prop where
  fold : ∀ a, |(∑ c, B.fold (a,c)*f c) - u a| ≤ e
  spread : ∀ c, |f c - ∑ a, B.spread (c,a)*u a| ≤ e

theorem expand (h : ∀ a, |u a-v a| ≤ e) (c : κ) :
    |(∑ a, B.spread (c,a)*u a) - ∑ a, B.spread (c,a)*v a| ≤ spreadCost B*e := by
  rw [← sum_sub_distrib,spreadCost,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a _ => ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul (single_le_sum (f := fun d => |B.spread (d,a)|)
    (fun _ _ => abs_nonneg _) (mem_univ c)) (h a) (abs_nonneg _) (by positivity)

variable {B}

theorem Estimate.mono (h : Estimate B f u d) (hd : d ≤ e) : Estimate B f u e :=
  ⟨fun a => (h.fold a).trans hd,fun c => (h.spread c).trans hd⟩

theorem Estimate.transfer (he : 0 ≤ e) (h : Estimate B f u e)
    (hg : ∀ c, |g c - f c| ≤ e) : Estimate B g u ((fee B + 2)*e) := by
  have hf := fee_nonneg B
  refine ⟨fun a => (perturb B a _ _ _ he hg (h.fold a)).trans ?_,fun c => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) he
  refine (abs_sub_le _ _ _).trans ((add_le_add (hg c) (h.spread c)).trans ?_)
  rw [add_mul,two_mul]
  exact le_add_of_nonneg_left (mul_nonneg hf he)

theorem Estimate.project (h : Estimate B f u e) (he : 0 ≤ e) (data : B.PeriodData) (i : Fin r) :
    |data.project (fun a => ∑ c, B.fold (a,c)*f c) i - data.project u i| ≤
      ‖data.project‖*e := by
  let z := fun a => ∑ c, B.fold (a,c)*f c
  have hz : ‖z-u‖ ≤ e := (pi_norm_le_iff_of_nonneg he).mpr fun a => by
    rw [Pi.sub_apply,Real.norm_eq_abs]
    exact h.fold a
  rw [← Real.norm_eq_abs]
  simpa only [map_sub,Pi.sub_apply] using
    (norm_le_pi_norm (data.project (z-u)) i).trans ((data.project.le_opNorm (z-u)).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
