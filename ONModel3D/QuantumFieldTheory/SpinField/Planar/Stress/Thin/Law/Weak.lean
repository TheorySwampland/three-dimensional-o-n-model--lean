module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Signed
public import NonzeroQFT.MomentBound
public import NonzeroQFT.MomentTruncation

/-! # Uniform second moments and extraction in the strong Schwartz dual -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics
open scoped Topology

open OrderedPhase Laplace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s q : ℕ} {C : ℝ}

/-- All input fields, at the original scale and in every row. -/
structure Control (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℝ) : Prop where
  bounds : ∀ s : ℕ, 1 ≤ s → Bounds ν.toMeasure (H ν s) (Hπ ν s) C
  turn : ∀ s : ℕ, 1 ≤ s → HalfTurn ν.toMeasure (H ν s) (Hπ ν s)

theorem sample_pos_of_ne_zero {f : SpinTest 1} (hf : f ≠ 0) : 0 < sampleSeminorm 1 f := by
  by_contra! he
  apply hf
  apply SchwartzMap.ext
  intro x
  exact norm_le_zero_iff.mp ((norm_le_sampleSeminorm f x).trans he)

theorem smul_unit {f : SpinTest 1} (hf : f ≠ 0) :
    sampleSeminorm 1 ((sampleSeminorm 1 f)⁻¹ • f) ≤ 1 := by
  have h := sample_pos_of_ne_zero hf
  rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr h.le), inv_mul_cancel₀ h.ne']

theorem sq_scaled (h : Control ν C) (hs : 1 ≤ s) (hq : 1 ≤ q) (f : SpinTest 1) :
    (∫ ω, (ω f)^2 ∂(law ν s q).toMeasure) ≤ variance C * (sampleSeminorm 1 f)^2 := by
  by_cases hf : f = 0
  · simp [hf]
  have hh := sq_unit (h.bounds s hs) (h.turn s hs) hq (smul_unit hf)
  simp only [map_smul, smul_eq_mul, mul_pow, inv_pow, integral_const_mul] at hh
  exact (inv_mul_le_iff₀ (pow_pos (sample_pos_of_ne_zero hf) _)).mp hh |>.trans_eq (mul_comm _ _)

variable {s q : ℕ → ℕ} {μ : FieldLaw 1}

def laws (ν : ProbabilityMeasure (SpinConfiguration 2)) (s q : ℕ → ℕ) : ℕ → FieldLaw 1 :=
  fun n => law ν (s n) (q n)

theorem Control.extract (h : Control ν C) (hs : ∀ n, 1 ≤ s n) (hq : ∀ n, 1 ≤ q n) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw 1), StrictMono k ∧ Tendsto (laws ν s q ∘ k) atTop (𝓝 μ) := by
  refine exists_weak_subseq _ fun i => ?_
  let L : RealTest →L[ℝ] SpinTest 1 := SchwartzMap.postcompCLM
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ)))
  exact ⟨(sampleSeminorm 1).comp L.toLinearMap, variance C,
    (continuous_sampleSeminorm 1).comp L.continuous,
    variance_nonneg (h.bounds 1 le_rfl).nonneg,
    fun j f => ⟨integrable_law_sq (h.bounds _ (hs j)) _ (L f), sq_scaled h (hs j) (hq j) (L f)⟩⟩

private theorem push {X : Type} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    (h : Control ν C) (hs : ∀ n, 1 ≤ s n)
    (hw : Tendsto (laws ν s q) atTop (𝓝 μ))
    (F : SpinField.Field 1 → X) (hF : Continuous F) :
    Tendsto (fun n => ν.map (F ∘ grid ν (s n) (q n))) atTop (𝓝 (μ.map F)) := by
  apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hw hF).congr
  intro n
  apply Subtype.ext
  exact Measure.map_map hF.measurable (measurable_grid (h.bounds _ (hs n)) _)

theorem weak (h : Control ν C) (hs : ∀ n, 1 ≤ s n)
    (hw : Tendsto (laws ν s q) atTop (𝓝 μ)) (f : RealTest) :
    Tendsto (fun n => ν.map (reading ν (s n) (q n) f))
      atTop (𝓝 (μ.map (fun ω => ω (componentTest 0 f)))) := by
  simpa only [Function.comp_def, grid_component] using
    push h hs hw (fun ω => ω (componentTest 0 f)) (continuous_eval_const _)

theorem joint (h : Control ν C) (hs : ∀ n, 1 ≤ s n)
    (hw : Tendsto (laws ν s q) atTop (𝓝 μ)) (m : ℕ) (f : Fin m → RealTest) :
    Tendsto (fun n => ν.map (fun σ i => reading ν (s n) (q n) (f i) σ))
      atTop (𝓝 (μ.map (fun ω i => ω (componentTest 0 (f i))))) := by
  simpa only [Function.comp_def, grid_component] using
    push h hs hw (fun ω i => ω (componentTest 0 (f i))) (continuous_pi fun _ => continuous_eval_const _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law
end
