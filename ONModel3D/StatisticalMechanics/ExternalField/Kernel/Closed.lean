module

public import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Basic

/-! The Gibbs correspondence is closed jointly in the inverse temperature,
the direction and strength of the field, and the law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open Filter MeasureTheory
open scoped InnerProductSpace Topology


variable {N : ℕ+}

theorem continuous_integral_joint {X : Type*} [TopologicalSpace X]
    (G : C(X × SpinConfiguration N, ℝ)) :
    Continuous fun p : X × ProbabilityMeasure (SpinConfiguration N) =>
      ∫ σ, G (p.1, σ) ∂p.2.toMeasure :=
  continuous_iff_continuousAt.mpr fun _ =>
    tendsto_integral_joint continuous_fst.continuousAt continuous_snd.continuousAt G

theorem isClosed_fieldGibbs (N : ℕ+) :
    IsClosed {p : (ℝ × Spin N × ℝ) × ProbabilityMeasure (SpinConfiguration N) |
      IsFieldGibbs p.1.1 p.1.2.1 p.1.2.2 p.2} := by
  simp only [isFieldGibbs_iff, Set.ofPred_forall]
  refine isClosed_iInter fun Λ => isClosed_iInter fun F => isClosed_eq ?_ ?_
  · exact (ProbabilityMeasure.continuous_integral_continuousMap F).comp continuous_snd
  · exact continuous_integral_joint ⟨_, continuous_fieldResample_joint Λ F⟩

/-- Local limits with converging parameters stay Gibbs. -/
theorem fieldGibbs_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {t : ι → ℝ × Spin N × ℝ}
    {u : ι → ProbabilityMeasure (SpinConfiguration N)} {q : ℝ × Spin N × ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration N)} (ht : Tendsto t l (𝓝 q))
    (hu : Tendsto u l (𝓝 ν)) (hg : ∀ᶠ i in l, IsFieldGibbs (t i).1 (t i).2.1 (t i).2.2 (u i)) :
    IsFieldGibbs q.1 q.2.1 q.2.2 ν :=
  (isClosed_fieldGibbs N).mem_of_tendsto (ht.prodMk_nhds hu) hg

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
