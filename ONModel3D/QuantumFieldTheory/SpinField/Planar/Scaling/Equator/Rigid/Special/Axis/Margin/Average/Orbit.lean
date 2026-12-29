module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Clock

/-! The bounded real-time operators act jointly continuously on vectors. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Filter MeasureTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E}

theorem Clock.real_strong (h : Clock C Ω) (x : E) : Continuous (fun t : ℝ => C (t : ℂ) x) :=
  (h.strong x).comp_continuous Complex.continuous_ofReal (fun _ => by simp)

theorem Clock.real_joint (h : Clock C Ω) : Continuous (fun p : ℝ × E => C (p.1 : ℂ) p.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  rw [Metric.continuousAt_iff']
  intro ε hε
  have ht := ((h.real_strong p.2).comp continuous_fst).tendsto p
  filter_upwards [Metric.tendsto_nhds.mp ht _ (half_pos hε),
    Metric.tendsto_nhds.mp (continuous_snd.tendsto p) _ (half_pos hε)] with q hq hq'
  refine (dist_triangle _ (C (q.1 : ℂ) p.2) _).trans_lt ?_
  have hb : dist (C (q.1 : ℂ) q.2) (C (q.1 : ℂ) p.2) ≤ dist q.2 p.2 := by
    rw [dist_eq_norm,← map_sub,dist_eq_norm]
    exact ((C _).le_of_opNorm_le (h.bound (by simp)) _).trans_eq (one_mul _)
  exact (add_le_add hb le_rfl).trans_lt ((add_lt_add hq' hq).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
