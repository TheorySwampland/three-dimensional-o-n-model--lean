module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Stabilizer

/-! The stabilizer average preserves all spherical integrals tested
against the fixed coordinate. On a lattice law the same group integral
can be taken outside the expectation at the origin. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory

variable {N : ℕ+}

theorem integral_fixedAverage_comp (i : Fin N) {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {v : X → SpinSpace N} (hv : Continuous v)
    {F : SpinSpace N → ℝ} (hf : Continuous F) :
    (∫ x, fixedAverage i F (v x) ∂μ) =
      ∫ g : ↥(fixGroup i), (∫ x, F (spinAction g.val (v x)) ∂μ) ∂(uniformFix i).toMeasure := by
  let f := fun x => fun g : ↥(fixGroup i) => F (spinAction g.val (v x))
  have hc : Continuous f.uncurry :=
    hf.comp ((continuous_fixAction i).comp (continuous_snd.prodMk (hv.comp continuous_fst)))
  exact integral_integral_swap (μ := μ) (ν := (uniformFix i).toMeasure)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))

theorem integral_fixedAverage_mul (i : Fin N) {F : SpinSpace N → ℝ} (hf : Continuous F)
    {G : ℝ → ℝ} (hg : Continuous G) :
    (∫ s : Spin N, fixedAverage i F s.val * G (s.val i) ∂sphereLaw N) =
      ∫ s : Spin N, F s.val * G (s.val i) ∂sphereLaw N := by
  let H (x : SpinSpace N) := F x * G (x i)
  have hH : Continuous H := hf.mul (hg.comp (EuclideanSpace.proj i).continuous)
  have he (x : SpinSpace N) : fixedAverage i F x * G (x i) = fixedAverage i H x := by
    simp only [fixedAverage, H, spinAction_coord, integral_mul_const]
  have hr (g : ↥(fixGroup i)) :
      (∫ s : Spin N, H (spinAction g.val s.val) ∂sphereLaw N) =
        ∫ s : Spin N, H s.val ∂sphereLaw N :=
    (rotateSpin_measurePreserving (spinAction g.val)).integral_comp
      (rotateSpin (spinAction g.val)).measurableEmbedding (fun s => H s.val)
  simp_rw [he]
  rw [integral_fixedAverage_comp i (sphereLaw N) continuous_subtypeVal hH]
  simp only [hr, integral_const, probReal_univ, one_smul]
  rfl

theorem integral_fixedAverage_origin (i : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    {F : SpinSpace N → ℝ} (hf : Continuous F) :
    (∫ σ, fixedAverage i F (σ 0).val ∂ν.toMeasure) =
      ∫ g : ↥(fixGroup i), (∫ σ, F (spinAction g.val (σ 0).val) ∂ν.toMeasure)
        ∂(uniformFix i).toMeasure :=
  integral_fixedAverage_comp i ν.toMeasure (continuous_subtypeVal.comp (continuous_apply 0)) hf

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
