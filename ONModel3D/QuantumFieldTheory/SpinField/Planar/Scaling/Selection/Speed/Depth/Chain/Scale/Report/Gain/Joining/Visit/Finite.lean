module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Stationary
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Stationary.Trial

/-! Fixed-depth weak convergence of the positive trials suffices.
The depth is chosen before the trial size. The limiting table is
fixed by the channel as a consequence of the finite update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Stationary

open Filter Reference
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel m A} {U : Reader A} {P : Table A}
    {M : SpinTest 2 → ℝ} {p : Seminorm ℝ (SpinTest 2)} {μ : FieldLaw 2}
    {Ω : ℕ → Type} [∀ n, TopologicalSpace (Ω n)] [∀ n, MeasurableSpace (Ω n)]
    [∀ n, CompactSpace (Ω n)] [∀ n, OpensMeasurableSpace (Ω n)] {T : ∀ n, Tilt (Ω n)}

omit [∀ n, CompactSpace (Ω n)] [∀ n, OpensMeasurableSpace (Ω n)] in
theorem symmetric_of_translation (L : Tilt.Calibration T p M) (ht : Translation (line M)) :
    Symmetric T := by
  intro i f
  filter_upwards [L.ratio_limit (Reference.translate i f),L.ratio_limit f,ht i f]
    with t h₁ h₂ he
  simpa only [he,sub_self] using h₁.sub h₂

theorem FiniteAt.of_limit (L : Tilt.Calibration T p M) (ht : Translation (line M))
    (hg : Reference.Generates (line M) μ) (hr : Meet.Restart.Regular U)
    (h : ∀ s a, Tendsto (fun k => K.advance^[k] (U.initial μ) s a) atTop (𝓝 (P s a))) :
    FiniteAt K U M P := by
  have hf : K.advance P = P := by
    funext s a
    have hl : Tendsto (fun n => K.advance^[n+1] (U.initial μ) s a)
        atTop (𝓝 (K.advance P s a)) := by
      simp only [Function.iterate_succ_apply',Channel.advance]
      exact tendsto_finsetSum _ fun y _ => (h _ y).mul_const _
    exact tendsto_nhds_unique hl ((h s a).comp (tendsto_add_atTop_nat 1))
  refine ⟨Ω,inferInstance,inferInstance,inferInstance,inferInstance,T,p,⟨L⟩,
    symmetric_of_translation L ht,hr,fun s a δ hδ => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (h s a) δ hδ] with k hk
  have hc := trial_read K L hg hr k s a
  rw [Reader.depth] at hc
  rw [show K.advance^[k] P = P from Function.IsFixedPt.iterate hf k]
  exact ((hc.dist tendsto_const_nhds).eventually_lt_const hk).mono fun _ he => he.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Stationary
end
