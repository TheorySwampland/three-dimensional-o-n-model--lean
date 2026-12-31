module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Germ

/-! The calibration controls an exponential moment on one seminorm
ball even after passage to the true law. This is done independently
of the size of the germ on a particular test line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical

open MeasureTheory ProbabilityTheory Filter Reference
open scoped Topology

variable {p : Seminorm ℝ (SpinTest 2)} {B C : ℝ} {μ ν Q : FieldLaw 2}
    {u : ℕ → FieldLaw 2} {G F : Reference.Source}

theorem bounded_limit (h : ∀ n, Reference.Bounded p B (u n)) (ht : Tendsto u atTop (𝓝 μ)) :
    Reference.Bounded p B μ := by
  intro f hf
  let g := fun ω : Field 2 => Real.exp (ω f / 2)
  have hg : Continuous g := ((continuous_eval_const f).div_const 2).rexp
  have he (ω : Field 2) : g ω ^ 2 = Real.exp (ω f) := by
    unfold g
    rw [sq,← Real.exp_add,add_halves]
  have hi (n) : Integrable (fun ω => g ω ^ 2) (u n).toMeasure ∧
      (∫ ω, g ω ^ 2 ∂(u n).toMeasure) ≤ B := by
    simpa only [he] using h n f hf
  simpa only [he] using NonzeroQFT.integrable_sq_and_integral_le_of_tendsto ht hg
    (fun n => (hi n).1) (fun n => (hi n).2)

theorem bounded_interior (h : Reference.Bounded p B μ) (f : SpinTest 2) :
    0 ∈ interior (integrableExpSet (fun ω : Field 2 => ω f) μ.toMeasure) := by
  have ht : Tendsto (fun t : ℝ => ‖t‖ * p f) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => ‖t‖ * p f) by fun_prop).tendsto 0
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [ht.eventually_le_const zero_lt_one] with t ht'
  have hh := (h (t • f) (by rwa [map_smul_eq_mul])).1
  change Integrable (fun ω : Field 2 => Real.exp (t * ω f)) μ.toMeasure
  simpa only [map_smul,smul_eq_mul] using hh

theorem Experiment.bounded (e : Experiment Q p C G) (h : Reference.Generates G μ) :
    Continuous p ∧ Reference.Bounded p (envelope C) μ := by
  obtain ⟨I,X,hI,hX,d,M,L,hC,he,_⟩ := e
  have hr := L.ratio_bound.mono fun _ hn f hf => (hn f hf).trans
    (mul_le_mul_of_nonneg_right hC (Real.exp_pos 1).le)
  have hb := L.small.bounded (mul_nonneg (L.nonneg.trans hC) (Real.exp_pos _).le) hr
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  exact ⟨L.continuous,bounded_limit (u := fun n => (d.trial Q (n+N)).law)
    (fun n => hN _ (Nat.le_add_left _ _))
    ((L.tendsto (reidentify h he)).comp (tendsto_add_atTop_nat N))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical
end
