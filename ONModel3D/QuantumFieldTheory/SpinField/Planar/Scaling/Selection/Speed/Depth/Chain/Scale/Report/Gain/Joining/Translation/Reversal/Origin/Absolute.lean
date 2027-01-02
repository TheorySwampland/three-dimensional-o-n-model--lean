module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Majorant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Coefficient

/-! Control both sums using the actual input norm and the Banach norm of the measured table. Full volume factors may stay in front of the geometric series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {X : Finset Site} {B t z : ℝ} {α : ℂ}
    {D : Record F W η θ B X} {T : Reading W} {x : ℕ → N W}

theorem summable_reverse (D : Record F W η θ B X) {C : ℝ}
    (hC : 1 ≤ C) (hx : ∀ n, ‖x n‖ ≤ C^(X.card+n))
    (ht : D.majorant C * |t| ≤ 1/2) :
    Summable fun n => ‖t^n • D.reverse x n‖ := by
  have hg := zero_le_one.trans (D.majorant_one hC)
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    (hasSum_geometric_two.summable.mul_left (D.majorant C ^ X.card))
  rw [norm_smul,norm_pow,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (D.reverse_bound x hC hx n)
    (pow_nonneg (abs_nonneg _) _)).trans ?_
  rw [mul_left_comm,mul_comm (|t|^n),← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hg (abs_nonneg _)) ht n) (pow_nonneg hg _)

theorem summable_table {f : ℝ → Table.Map W} (hf : AnalyticAt ℝ f 0)
    (he : ∀ j, T η j = Arc.coeff 0 f j) :
    ∀ᶠ t in 𝓝 (0:ℝ), Summable fun j => ‖t^j • T η j‖ := by
  filter_upwards [Metric.eball_mem_nhds (0:ℝ) hf.choose_spec.radius_pos] with t ht
  simpa only [he,Arc.coeff,dite_eq_left hf,FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    using hf.choose.summable_norm_apply ht

theorem summable_pair (hx : Summable fun n => ‖t^n • x n‖)
    (ht : Summable fun j => ‖t^j • T η j‖) :
    Summable (diagonals T η x t) := by
  refine Summable.of_norm_bounded (hx.mul_of_nonneg ht (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _)) ?_
  rintro ⟨i,j⟩
  have h := (N.eval W (t^i • x i)).le_of_opNorm_le
    (((N.eval W).le_of_opNorm_le (N.norm_eval_le W) (t^i • x i)).trans_eq (one_mul _))
    (t^j • T η j)
  rw [map_smul,map_smul,_root_.smul_apply,smul_eq_mul,smul_eq_mul] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
