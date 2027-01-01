module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Physical

/-! Compact-support moment convergence suffices for weak convergence throughout a common source experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment

open MeasureTheory ProbabilityTheory Filter
open Critical.Interaction (Kernel)
open Reference (uniform_even)
open scoped Topology

variable {μ Q : FieldLaw 2} {G : Reference.Source} {p : Seminorm ℝ (SpinTest 2)}
    {A C : ℝ} {u : ℕ → FieldLaw 2}

theorem convergence (hp : Continuous p) (hB : ∀ n, Reference.Bounded p A (u n))
    (hg : Reference.Generates G μ)
    (h : ∀ f : SpinTest 2, HasCompactSupport ⇑f → ∀ r : ℕ,
      Tendsto (fun n => ∫ ω, (ω f)^r ∂(u n).toMeasure) atTop
        (𝓝 (∫ ω, (ω f)^r ∂μ.toMeasure))) : Tendsto u atTop (𝓝 μ) := by
  refine tendsto_of_subseq_tendsto fun b hb => ?_
  obtain ⟨j,ν,hj,hν⟩ := OrderedPhase.exists_fieldLimit_subseq (u ∘ b) p hp
    ((uniform_even hB).comp b)
  have hu : Reference.Bounded p A ν := bounded_limit (fun i => hB (b (j i))) hν.1
  have he : ν = μ := by
    apply compact_unique (bounded_interior hu) hg.interior_zero
    intro f hf r
    have ht := (hν.2 r (fun _ => f)).2.2
    simp only [mixedMoment,Fin.prod_const,Function.comp_apply] at ht
    exact tendsto_nhds_unique ht ((h f hf r).comp (hb.comp hj.tendsto_atTop))
  exact ⟨j,he ▸ hν.1⟩

variable {I : Type} {l : Filter I} [l.IsCountablyGenerated] {P : I → FieldLaw 2}
    {Z : I → Reference.Source} {K : Kernel 2} {k : I → Kernel 2} {δ : I → ℝ}

theorem compact_limit (hg : Reference.Generates G μ) (hK : RepresentsCompactMoments μ K)
    (h : ∀ᶠ i in l, Reference.Generates (Z i) (P i) ∧
      Spherical.Physical Q p C (Z i) (P i) (k i) (δ i))
    (ht : ∀ f : SpinTest 2, HasCompactSupport ⇑f → ∀ n,
      Tendsto (fun i => diagonal (k i) f n) l (𝓝 (diagonal K f n))) :
    Tendsto P l (𝓝 μ) := by
  refine tendsto_iff_seq_tendsto.mpr fun s hs => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.eventually h)
  let b := fun n => s (n+N)
  have hb : Tendsto b atTop l := hs.comp (tendsto_add_atTop_nat N)
  have he (n : ℕ) : Reference.Generates (Z (b n)) (P (b n)) ∧
      Spherical.Physical Q p C (Z (b n)) (P (b n)) (k (b n)) (δ (b n)) :=
    hN _ (Nat.le_add_left _ _)
  have hB (n) := (he n).2.experiment.bounded (he n).1
  apply (tendsto_add_atTop_iff_nat N).mp
  refine convergence (u := P ∘ b) (hB 0).1 (fun n => (hB n).2) hg ?_
  intro f hf r
  rw [compact_power (products hg) hK hf]
  exact ((ht f hf r).comp hb).congr fun n =>
    (compact_power (products (he n).1) (he n).2.moments hf r).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment
end
