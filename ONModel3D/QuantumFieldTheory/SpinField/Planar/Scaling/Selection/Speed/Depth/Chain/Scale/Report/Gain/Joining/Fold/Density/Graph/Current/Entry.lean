module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Physical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read a signed density on the full measured basis before projecting to the normalized period variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current

open Network Finset
open Network.Flow (Frame Wide)
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400


variable {T ι : Type} [MeasurableSpace T] [Fintype ι] [MeasurableSpace ι] {τ : ℝ}

abbrev Sheets (T ι : Type) [MeasurableSpace T] [MeasurableSpace ι] :=
  Table.Map (ℤ × T × ι)

def entry (T ι : Type) [MeasurableSpace T] [Fintype ι] [MeasurableSpace ι]
    (τ : ℝ) (j : ℤ) : Sheets T ι →L[ℝ] (ι → ℝ) →L[ℝ] Table.Map T :=
  ∑ i, (StrongDual.smulRightL ℝ (ι → ℝ) (Table.Map T)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)).comp
      (Flow.pullback (fun t => (j,t,i)) (measurable_const.prodMk (measurable_id.prodMk measurable_const))
        (fun _ => τ^j.natAbs) measurable_const (abs_nonneg _) fun _ => le_rfl)

theorem entry_apply (τ : ℝ) (j : ℤ) (y : Sheets T ι) (g : ι → ℝ) (t : T) :
    entry T ι τ j y g t = ∑ i, g i * (τ ^ j.natAbs * y (j,t,i)) := by
  rw [entry,_root_.sum_apply,_root_.sum_apply]
  exact map_sum (Table.eval t) _ _

theorem entry_single [DecidableEq ι] (τ : ℝ) (j : ℤ) (y : Sheets T ι) (i : ι) (t : T) :
    entry T ι τ j y (Pi.single i 1) t = τ ^ j.natAbs * y (j,t,i) := by
  rw [entry_apply]
  simp [Pi.single_apply]

theorem entry_bound (T ι : Type) [MeasurableSpace T] [Fintype ι] [MeasurableSpace ι]
    (ht : 0 ≤ τ) (j : ℤ) :
    ‖entry T ι τ j‖ ≤ Fintype.card ι * τ^j.natAbs := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun y g => ?_
  refine (Table.norm_le (by positivity)).mpr fun t => ?_
  rw [entry_apply]
  calc
    _ ≤ ∑ _ : ι, ‖g‖ * (τ^j.natAbs * ‖y‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (pow_nonneg ht _)]
      exact mul_le_mul (norm_le_pi_norm g i)
        (mul_le_mul_of_nonneg_left (Table.norm_eval_le y _) (pow_nonneg ht _))
        (by positivity) (norm_nonneg g)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current
end
