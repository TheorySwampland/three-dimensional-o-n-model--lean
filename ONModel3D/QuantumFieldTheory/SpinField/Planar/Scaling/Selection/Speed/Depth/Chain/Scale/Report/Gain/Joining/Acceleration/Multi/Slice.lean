module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Multi.Gather

/-! On a common parameter neighborhood the Lipschitz error after the
linear term is small simultaneously in every member of the family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Multi.Series

open Filter
open Acceleration.Bundle (Sheet)
open scoped Topology ENNReal

variable {ι E U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {B : ℝ}
    (s : ι → Series U E) (hb : 0 < B) (h : ∀ i n, ‖(s i).terms n‖ ≤ B^n)

variable [CompleteSpace E] {J : U →L[ℝ] E}

include hb h in
theorem common_slice (hj : ∀ i x, (s i).terms 1 (fun _ => (0,x)) = J x)
    {η : ℝ} (hη : 0 < η) :
    ∃ r > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ∀ i x, ‖x‖ ≤ r → ∀ y, ‖y‖ ≤ r →
      ‖(s i).run t x - J x - ((s i).run t y - J y)‖ ≤ η*‖x-y‖ := by
  let S := gather s hb h
  have hh := S.expansion.hasStrictFDerivAt.isLittleO.def hη
  rw [nhds_prod_eq,Filter.Eventually,mem_prod_same_iff] at hh
  obtain ⟨a,ha,hh⟩ := hh
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem ha (gather_run s hb h))
  refine ⟨r/2,half_pos hr,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with t ht i x hx y hy
  rw [Metric.mem_ball,dist_zero_right] at ht
  have hu (u : U) (hu : ‖u‖ ≤ r/2) : (t,u) ∈ Metric.ball (0:ℝ × U) r := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt ht (hu.trans_lt (half_lt_self hr))
  have h₁ := hs (hu x hx)
  have h₂ := hs (hu y hy)
  have he := hh (Set.mk_mem_prod h₁.1 h₂.1)
  change ‖S.run t x - S.run t y - S.terms 1 (fun _ => (t-t,x-y))‖ ≤ η*‖(t-t,x-y)‖ at he
  rw [sub_self,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] at he
  have hi := (lp.norm_apply_le_norm ENNReal.top_ne_zero _ i).trans he
  change ‖S.run t x i - S.run t y i - (s i).terms 1 (fun _ => (0,x-y))‖ ≤ _ at hi
  have h₁' : S.run t x i = (s i).run t x := h₁.2 i
  have h₂' : S.run t y i = (s i).run t y := h₂.2 i
  rw [h₁',h₂',hj,map_sub,sub_sub_sub_comm] at hi
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Multi.Series
end
