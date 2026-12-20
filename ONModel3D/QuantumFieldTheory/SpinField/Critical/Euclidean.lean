module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Compactness
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Moment
import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal

/-! Arbitrary prescribed meshes. All tests use a common subsequence,
including the probes used for strict positivity of the covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {z : Spacing → Spacing} {F : Spacing → SpinConfiguration N → Field N}
  {a : ℕ → Spacing} {μ : FieldLaw N}

/-- Taking a strict subsequence preserves vanishing of the mesh. -/
theorem Vanishing.subseq (ha : Vanishing a) {k : ℕ → ℕ} (hk : StrictMono k) :
    Vanishing (a ∘ k) := by
  unfold Vanishing at ha
  exact ha.comp hk.tendsto_atTop

theorem IsCriticalSpinState.magnetization_zero (hν : IsCriticalSpinState ν) :
    magnetization ν = 0 := by
  apply StatisticalMechanics.PhaseDiagram.magnetization_eq_zero_of_neg
  exact Subtype.ext (hν.orthogonal (LinearIsometryEquiv.neg ℝ)).map_eq

/-- All single-test powers can be evaluated in the original spin law. -/
theorem IsLatticeField.power_integral (hF : IsLatticeField z F)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (b : Spacing) (f : SpinTest N) (m : ℕ) :
    (∫ ω, (ω f)^m ∂(ν.map (F b)).toMeasure) = ∫ σ, (F b σ f)^m ∂ν.toMeasure := by
  have hc : Continuous (fun ω : Field N => ω f) := continuous_eval_const f
  exact integral_map (hF b).1.aemeasurable (hc.pow m).aestronglyMeasurable

theorem IsLatticeField.power_tendsto (hF : IsLatticeField z F)
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (f : SpinTest N) (m : ℕ) :
    Tendsto (fun j => ∫ σ, (F (a j) σ f)^m ∂ν.toMeasure) atTop
      (𝓝 (∫ ω, (ω f)^m ∂μ.toMeasure)) := by
  have ht := (hl.2 m (fun _ => f)).2.2
  simpa only [mixedMoment, Fin.prod_const, hF.power_integral] using ht

theorem IsLatticeField.centered_limit (hF : IsLatticeField z F) (hν : IsCriticalSpinState ν)
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (f : SpinTest N) : (∫ ω, ω f ∂μ.toMeasure) = 0 := by
  have ht := (hl.2 1 (fun _ => f)).2.2
  simp only [mixedMoment, Fin.prod_univ_one,
    hF.integral_zero hν.stationary hν.magnetization_zero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- The threshold and the lower bound may depend on the individual test.
They are used only after the common limiting law has been chosen. -/
theorem IsLatticeField.nondegenerate_limit (hF : IsLatticeField z F)
    (hν : IsCriticalSpinState ν) (ha : Vanishing a)
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (hlower : ∀ (i : Fin N) (f : RealTest), f ≠ 0 →
      ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ b : Spacing, b.val ≤ δ →
        c ≤ ∫ σ, (F b σ (componentTest i f))^2 ∂ν.toMeasure) :
    IsNondegenerate μ := by
  refine ⟨hF.centered_limit hν hl, fun i f hf => ?_⟩
  obtain ⟨c,δ,hc,hδ,hle⟩ := hlower i f hf
  refine hc.trans_le (ge_of_tendsto (hF.power_tendsto hl (componentTest i f) 2) ?_)
  filter_upwards [Tendsto.eventually_le_const hδ ha] with j hj
  exact hle (a j) hj

/-- Joint weak and mixed-moment extraction from single-component estimates
at small mesh. Neither reflection positivity nor uniqueness of the input
state is needed for this step. -/
theorem IsLatticeField.exists_fieldLimit_subseq (hF : IsLatticeField z F)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (ha : Vanishing a)
    {δ : ℝ} (hδ : 0 < δ)
    (hupper : ∀ (i : Fin N) (m : ℕ), ∃ (p : Seminorm ℝ RealTest) (A : ℝ),
      Continuous p ∧ 0 ≤ A ∧ ∀ b : Spacing, b.val ≤ δ → ∀ f : RealTest,
      (∫ σ, (F b σ (componentTest i f))^(2*m) ∂ν.toMeasure) ≤ A * (p f)^(2*m)) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw N), StrictMono k ∧
      HasFieldLimit atTop (fun j => ν.map (F (a (k j)))) μ := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (Tendsto.eventually_le_const hδ ha)
  let ρ (j : ℕ) := ν.map (F (a (j + J)))
  have hu (i : Fin N) (m : ℕ) : ∃ (p : Seminorm ℝ RealTest) (A : ℝ),
      Continuous p ∧ 0 ≤ A ∧ ∀ j (f : RealTest),
      Integrable (fun ω : Field N => (ω (componentTest i f))^(2*m)) (ρ j).toMeasure ∧
      (∫ ω, (ω (componentTest i f))^(2*m) ∂(ρ j).toMeasure) ≤ A * (p f)^(2*m) := by
    obtain ⟨p,A,hp,hA,h⟩ := hupper i m
    refine ⟨p,A,hp,hA,fun j f => ⟨?_,?_⟩⟩
    · exact hF.integrable ν _ ((continuous_eval_const (componentTest i f)).pow _)
    · unfold ρ
      rw [hF.power_integral]
      exact h _ (hJ _ (Nat.le_add_left _ _)) f
  obtain ⟨l,μ,hl,hw⟩ := exists_weak_subseq ρ (fun i => hu i 1)
  refine ⟨fun j => l j + J, μ, hl.add_const J, hasFieldLimit_of_even_moments hw ?_⟩
  intro i m f
  obtain ⟨p,A,_,_,h⟩ := hu i m
  exact ⟨A * (p f)^(2*m), fun j => h (l j) f⟩

/-- The Euclidean extraction applies to any prescribed sequence, with one
state and one field fixed before the sequence is supplied. -/
theorem exists_euclidean_subseq (hν : IsCriticalSpinState ν) (hF : IsLatticeField z F)
    {δ : ℝ} (hδ : 0 < δ)
    (hupper : ∀ (i : Fin N) (m : ℕ), ∃ (p : Seminorm ℝ RealTest) (A : ℝ),
      Continuous p ∧ 0 ≤ A ∧ ∀ b : Spacing, b.val ≤ δ → ∀ f : RealTest,
      (∫ σ, (F b σ (componentTest i f))^(2*m) ∂ν.toMeasure) ≤ A * (p f)^(2*m))
    (hlower : ∀ (i : Fin N) (f : RealTest), f ≠ 0 →
      ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ b : Spacing, b.val ≤ ε →
        c ≤ ∫ σ, (F b σ (componentTest i f))^2 ∂ν.toMeasure)
    (a : ℕ → Spacing) (ha : Vanishing a) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw N), StrictMono k ∧ Vanishing (a ∘ k) ∧
      HasFieldLimit atTop (fun j => ν.map (F ((a ∘ k) j))) μ ∧ IsNondegenerate μ := by
  obtain ⟨k,μ,hk,hl⟩ := hF.exists_fieldLimit_subseq ν ha hδ hupper
  exact ⟨k,μ,hk,ha.subseq hk,hl,hF.nondegenerate_limit hν (ha.subseq hk) hl hlower⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
