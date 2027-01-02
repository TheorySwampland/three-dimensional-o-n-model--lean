module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Project.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Collect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Observable
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Charge the two finite changes of basis before estimating the measured arm. The intermediary matrix has the sampling times of the individual words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Project

open Finset Network WordJet PowerSeries
open Lag.Axis (fee fee_nonneg)
open scoped Classical

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) {A δ ρ : ℝ} {m n k : ℕ}

def spreadCost := ∑ c, ∑ d, |B.spread (d,c)|

theorem spread_nonneg : 0 ≤ spreadCost B := by unfold spreadCost; positivity

theorem perturb (a : ι) (x y : κ → ℝ) (z : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ i, |x i-y i| ≤ δ) (hz : |(∑ i, B.fold (a,i)*y i)-z| ≤ δ) :
    |(∑ i, B.fold (a,i)*x i)-z| ≤ (fee B + 1)*δ := by
  have hu := Lag.Axis.folded B a (fun i => x i-y i) hδ h
  simp only [mul_sub,sum_sub_distrib] at hu
  exact (abs_sub_le _ _ _).trans ((add_le_add hu hz).trans_eq (by ring))

theorem coefficient (a c : ι) (T M : κ → κ → ℝ) (w : ℝ)
    (hA : 0 ≤ A) (hδ : δ ≤ A) (ht : ∀ i d, |T i d| ≤ A)
    (hm : ∀ i d, |T i d-M i d| ≤ δ)
    (hw : w = ∑ p : κ × κ, M p.1 p.2 * (B.fold (a,p.1)*B.spread (p.2,c))) :
    |w| ≤ (2*fee B*spreadCost B)*A := by
  have hv (d : κ) : |Reconcile.Projection.row B.fold M a d| ≤ fee B * (A+A) := by
    apply Lag.Axis.folded B a (fun i => M i d) (add_nonneg hA hA)
    intro i
    have hu := (abs_sub_comm ..).trans_le ((hm i d).trans hδ)
    simpa only [sub_add_cancel] using
      (abs_add_le (M i d-T i d) (T i d)).trans (add_le_add hu (ht i d))
  have hs : ∑ d, |B.spread (d,c)| ≤ spreadCost B :=
    single_le_sum (f := fun t => ∑ d, |B.spread (d,t)|)
      (fun _ _ => by positivity) (mem_univ c)
  rw [hw,Reconcile.Projection.collect]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (le_trans
    (mul_le_mul_of_nonneg_left hs (mul_nonneg (fee_nonneg B) (add_nonneg hA hA)))
    (le_of_eq (by ring))))
  rw [mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hv d) (abs_nonneg _)

theorem intertwine (a : ι) (c : κ) (T M : κ → κ → ℝ) (W : ι → ℝ)
    (hδ : 0 ≤ δ) (hm : ∀ i d, |T i d-M i d| ≤ δ)
    (hp : |(∑ b, W b * B.fold (b,c)) - ∑ i, B.fold (a,i)*M i c| ≤ δ) :
    |(∑ b, W b * B.fold (b,c)) - ∑ i, B.fold (a,i)*T i c| ≤ (fee B+1)*δ := by
  rw [abs_sub_comm]
  exact perturb B a (fun i => T i c) (fun i => M i c) _ hδ (fun i => hm i c)
    ((abs_sub_comm ..).trans_le hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Project
end
