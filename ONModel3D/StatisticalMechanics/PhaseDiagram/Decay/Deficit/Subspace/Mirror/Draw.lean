module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Mirror.Factor

/-! Identifying mixed products of two draws with the corresponding translated mirror estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory Table.Moment Finset Stiffness Markov CenterPlane

variable {N : ℕ+} {p : ℤ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {β : ℝ} {F G : SpinConfiguration N → ℝ}

theorem Front.lower (h : Front p F) :
    StronglyMeasurable[observed N (lower 0 p)] fun σ => F (flip p σ) := by
  refine (measurable_observed (h.continuous.comp (Mirror.continuous_flip p)).measurable
    (show DependsOn (fun σ => F (flip p σ)) (Stiffness.Markov.lower 0 p) from ?_)).stronglyMeasurable
  intro σ τ he
  refine h.support fun x hx => he _ ?_
  change reflect p x 0 ≤ p
  change p ≤ x 0 at hx
  simp [reflect]
  omega

/-- Off-diagonal form of the equality of a reflected pairing with the
product of two predictions. -/
theorem reflected_product (h : Threshold.BoundaryState β ν) (hF : Front p F) (hG : Front p G) :
    (∫ σ, F σ * G (flip p σ) ∂ν.toMeasure) =
      ∫ σ, (∫ τ, F τ ∂draw ν p σ) * (∫ τ, G τ ∂draw ν p σ) ∂ν.toMeasure := by
  have hf := hF.continuous.comp (Mirror.continuous_flip p)
  have hg := hG.continuous.comp (Mirror.continuous_flip p)
  have hm := integral_mirror_mul h.pos (Mirror.Small.phase h)
    (hf.memLp_of_hasCompactSupport (.of_compactSpace _)) hF.lower
    (hg.memLp_of_hasCompactSupport (.of_compactSpace _)) hG.lower
  simp only [Mirror.Small.reindex_eq, Mirror.flip_twice, Function.comp_apply] at hm
  refine hm.trans (integral_congr_ae ?_)
  have hf' := (Mirror.Small.front_given h hF.continuous hF.support).symm.trans
    (predict_draw ν p hF.bounded)
  have hg' := (Mirror.Small.front_given h hG.continuous hG.support).symm.trans
    (predict_draw ν p hG.bounded)
  filter_upwards [hf', hg'] with σ h₁ h₂
  exact congrArg₂ (· * ·) h₁ h₂

/-- Every finite product of overlaps and mixed pairings transfers to the
original spin measure before taking absolute values. -/
theorem Factors.reflected {Z : SpinConfiguration N × SpinConfiguration N → ℝ}
    (hZ : Factors p Z) (h : Threshold.BoundaryState β ν) :
    (∫ σ, ∫ z, Z z ∂(draw ν p σ).prod (draw ν p σ) ∂ν.toMeasure) =
      ∫ σ, Z (σ, flip p σ) ∂ν.toMeasure := by
  obtain ⟨I, _, F, G, hF, hG, hZ⟩ := hZ
  have hi (i) : Bounded (fun z : SpinConfiguration N × SpinConfiguration N =>
      F i z.1 * G i z.2) :=
    ((hF i).bounded.comp measurable_fst).mul ((hG i).bounded.comp measurable_snd)
  have ht (i) : Bounded (fun σ => (∫ τ, F i τ ∂draw ν p σ) * (∫ τ, G i τ ∂draw ν p σ)) :=
    (((hF i).bounded.comp measurable_snd).kernel (draw ν p)).mul
      (((hG i).bounded.comp measurable_snd).kernel (draw ν p))
  have hj (i) : Bounded (fun σ => F i σ * G i (flip p σ)) :=
    (hF i).bounded.mul ((hG i).bounded.comp (Mirror.continuous_flip p).measurable)
  have he (σ : SpinConfiguration N) :
      (∫ z, Z z ∂(draw ν p σ).prod (draw ν p σ)) =
        ∑ i, (∫ τ, F i τ ∂draw ν p σ) * ∫ τ, G i τ ∂draw ν p σ := by
    simp_rw [hZ]
    rw [integral_finsetSum _ fun i _ => (hi i).integrable _]
    exact sum_congr rfl fun i _ => integral_pair_mul _ _ _
  simp_rw [he, hZ]
  rw [integral_finsetSum _ fun i _ => (ht i).integrable _,
    integral_finsetSum _ fun i _ => (hj i).integrable _]
  exact sum_congr rfl fun i _ => (reflected_product h (hF i) (hG i)).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
