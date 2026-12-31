module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Multi.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Multilinear

/-! Put all initial expansions in one bounded array. Evaluation at any
coordinate on the common ball recovers the original sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Multi.Series

open Filter
open Acceleration.Bundle (Sheet)
open scoped Topology ENNReal

variable {ι E U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {B : ℝ}
    (s : ι → Series U E) (hb : 0 < B) (h : ∀ i n, ‖(s i).terms n‖ ≤ B^n)

def gather : Series U (Sheet ι E) where
  terms := Bundle.collect (F := fun _ : ι => E) hb.le (fun i => (s i).terms) h
  zero := by
    apply ContinuousMultilinearMap.ext
    intro x
    apply lp.ext
    funext i
    change (s i).terms 0 x = 0
    rw [(s i).zero,_root_.zero_apply]
  cost := ⟨B,hb,Bundle.collect_bound _ _ _⟩

theorem gather_apply (i : ι) (n : ℕ) (x : Fin n → ℝ × U) :
    (gather s hb h).terms n x i = (s i).terms n x := rfl

variable [CompleteSpace E]

theorem gather_run :
    ∀ᶠ p : ℝ × U in 𝓝 0, ∀ i, (gather s hb h).run p.1 p.2 i = (s i).run p.1 p.2 := by
  filter_upwards [(gather s hb h).expansion.eventually_hasSum] with p hp i
  rw [zero_add] at hp
  exact (hp.mapL (Bundle.get (fun _ : ι => E) i)).tsum_eq.symm

include hb h in
theorem common_origin :
    ∃ L > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, ‖(s i).run t 0‖ ≤ L*‖t‖ := by
  let S := gather s hb h
  obtain ⟨L,hL,hf⟩ := S.expansion.hasStrictFDerivAt.isBigO_sub.exists_pos
  have ht : Tendsto (fun t : ℝ => (t,(0:U))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨L,hL,?_⟩
  filter_upwards [ht.eventually (gather_run s hb h),
    (ht.prodMk_nhds tendsto_const_nhds).eventually hf.bound] with t hg he i
  change ‖S.run t 0 - S.run 0 0‖ ≤ L*‖(t,(0:U)) - 0‖ at he
  rw [S.base,sub_zero,sub_zero,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] at he
  rw [← hg i]
  exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (S.run t 0) i).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Multi.Series
end
