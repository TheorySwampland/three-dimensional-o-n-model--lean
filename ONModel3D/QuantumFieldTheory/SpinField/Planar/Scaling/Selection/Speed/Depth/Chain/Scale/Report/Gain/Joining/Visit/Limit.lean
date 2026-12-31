module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Bounded

/-! Recover weak convergence of the stationary field laws from
their source moments. The order of a moment is fixed before the
limit, and each test line may have its own Laplace radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical

open MeasureTheory ProbabilityTheory Filter Reference
open scoped Topology

variable {p : Seminorm ℝ (SpinTest 2)} {B C : ℝ} {μ ν Q : FieldLaw 2}
    {u : ℕ → FieldLaw 2} {G F : Reference.Source}

theorem field_limit_of_powers (hp : Continuous p) (hB : ∀ n, Reference.Bounded p B (u n))
    (hg : Reference.Generates G μ)
    (h : ∀ f : SpinTest 2, ∀ r : ℕ,
      Tendsto (fun n => ∫ ω, (ω f)^r ∂(u n).toMeasure) atTop
        (𝓝 (∫ ω, (ω f)^r ∂μ.toMeasure))) : Tendsto u atTop (𝓝 μ) := by
  refine tendsto_of_subseq_tendsto fun b hb => ?_
  obtain ⟨j,ν,hj,hν⟩ := OrderedPhase.exists_fieldLimit_subseq (u ∘ b) p hp
    ((uniform_even hB).comp b)
  have hν' : Reference.Bounded p B ν :=
    bounded_limit (fun n => hB (b (j n))) hν.1
  have he (f : SpinTest 2) (r : ℕ) :
      (∫ ω, (ω f)^r ∂ν.toMeasure) = ∫ ω, (ω f)^r ∂μ.toMeasure := by
    have h₁ := (hν.2 r (fun _ => f)).2.2
    simp only [mixedMoment,Fin.prod_const,Function.comp_apply] at h₁
    exact tendsto_nhds_unique h₁ ((h f r).comp (hb.comp hj.tendsto_atTop))
  have hv : Reference.Generates G ν := by
    intro f
    have hi := bounded_interior hν' f
    have hm := local_mgf hi (hg.interior_zero f) (he f)
    filter_upwards [hg f,hm,mem_interior_iff_mem_nhds.mp hi] with t ht hm' ht'
    exact ⟨ht',hm'.trans ht.2⟩
  exact ⟨j,hv.unique hg ▸ hν.1⟩

variable {I : Type} {l : Filter I} [l.IsCountablyGenerated]
    {P : I → FieldLaw 2} {Z : I → Reference.Source}

theorem field_limit (hg : Reference.Generates G μ)
    (hu : ∀ᶠ i in l, Reference.Generates (Z i) (P i) ∧ Experiment Q p C (Z i))
    (h : ∀ f r, Tendsto (fun i => iteratedDeriv r (Z i f) 0) l
      (𝓝 (iteratedDeriv r (G f) 0))) : Tendsto P l (𝓝 μ) := by
  refine tendsto_iff_seq_tendsto.mpr fun v hv => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hv.eventually hu)
  let b (n : ℕ) := v (n+N)
  have hb : Tendsto b atTop l := hv.comp (tendsto_add_atTop_nat N)
  have he (n : ℕ) : Reference.Generates (Z (b n)) (P (b n)) ∧ Experiment Q p C (Z (b n)) :=
    hN _ (Nat.le_add_left _ _)
  have hB (n) := (he n).2.bounded (he n).1
  apply (tendsto_add_atTop_iff_nat N).mp
  refine field_limit_of_powers (u := P ∘ b) (hB 0).1 (fun n => (hB n).2) hg fun f r => ?_
  rw [hg.moment]
  exact ((h f r).comp hb).congr fun n => ((he n).1.moment f r).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical
end
