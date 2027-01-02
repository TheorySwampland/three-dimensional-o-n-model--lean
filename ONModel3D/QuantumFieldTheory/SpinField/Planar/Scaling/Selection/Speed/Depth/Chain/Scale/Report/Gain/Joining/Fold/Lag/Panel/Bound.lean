module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Outer
import Mathlib.Tactic.Positivity

/-! Use unit directions only in the centered transport test. The finite outer coefficients are paid before taking any limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Finset Asymptotics Filter Network Meet
open scoped Topology

variable {X ι : Type} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {n N b k : ℕ}

theorem unit_window (hk : k ≠ 0)
    (G : ℕ → ℕ → X [×n]→L[ℝ] (X →L[ℝ] (ι → ℝ))) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ s in l, ∀ i ≤ depth w b s, ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 → ∀ a,
      |G s i (fun _ => x) y a| ≤ C * ‖w s^N‖) :
    OnWindow l w k n N b (fun s x i => G s i (fun _ => x)) := by
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with s hs x i hi
  have hx : ‖NormedSpace.normalize x‖ ≤ 1 := by
    by_cases hx : x = 0
    · simp [hx]
    exact (NormedSpace.norm_normalize hx).le
  have hp := mul_nonneg hC (norm_nonneg (w s^N))
  have hh : ‖G s i (fun _ => NormedSpace.normalize x)‖ ≤ C * ‖w s^N‖ := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hp fun y hy =>
      (pi_norm_le_iff_of_nonneg hp).mpr fun a => ?_
    rw [Real.norm_eq_abs]
    exact hs i hi _ hx _ hy.le a
  have he : G s i (fun _ => x) = ‖x‖^n • G s i (fun _ => NormedSpace.normalize x) := by
    simpa only [NormedSpace.norm_smul_normalize, prod_const,card_univ,Fintype.card_fin] using
      (G s i).map_smul_univ (fun _ => ‖x‖) (fun _ => NormedSpace.normalize x)
  rw [he,norm_smul,norm_mul]
  refine le_trans ?_ (le_mul_of_one_le_right (mul_nonneg hC (by positivity))
    (Real.one_le_exp_iff.mpr (mul_nonneg (lag_rate_pos hk).le (Nat.cast_nonneg i))))
  rw [← mul_assoc,mul_comm _ ‖‖x‖^n‖]
  exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame κ} {U : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {Y : Flow.Family → ℝ}
    (B : F.Solvable ι U r o Y)

def expense : ℝ := ∑ a, ∑ c, |B.fold (a,c)| * ∑ j, |F.ends.left c j|

theorem expense_nonneg : 0 ≤ expense B := by unfold expense; positivity

theorem outer_bound (u : ℝ) (f : Fin F.ends.count → ℝ) (a : ι)
    {Z : ℝ} (hz : 0 ≤ Z) (h : ∀ j, |u * f j| ≤ Z) :
    |u * ∑ c, B.fold (a,c) * ∑ j, F.ends.left c j * f j| ≤ expense B * Z := by
  have ht : ∑ c, |B.fold (a,c)| * ∑ j, |F.ends.left c j| ≤ expense B :=
    single_le_sum (f := fun a => ∑ c, |B.fold (a,c)| * ∑ j, |F.ends.left c j|)
      (fun _ _ => by positivity) (mem_univ a)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht hz)
  rw [mul_sum,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  rw [mul_left_comm,abs_mul,mul_assoc,mul_sum,sum_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun j _ => ?_)) (abs_nonneg _)
  rw [mul_left_comm,abs_mul]
  exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
