module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Compactness

/-! Every sequence of positive real scales tending to infinity has a
subsequence along which the centered field converges weakly on the
strong dual, with convergence of every joint moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {v : SpinSpace N} {R : ℕ → Scale}

theorem uniform_fluctuation_moments_of_infrared (he : InfraredControl β ν) (hβ : 0 < β)
    (hv : magnetization ν = v) (hR : ∀ j, 1 ≤ (R j).val) :
    HasUniformEvenMoments (fun j => ν.map (fluctuation v (R j))) (sampleSeminorm N) := by
  obtain ⟨C,hC,H⟩ := exists_fluctuation_even_bound_of_infrared hβ
  intro m
  refine ⟨((2*m).factorial : ℝ) * Real.exp (1/2) * C^m,by positivity,?_⟩
  intro j f
  have hc : Continuous (fun ω : Field N => (ω f)^(2*m)) := (continuous_eval_const f).pow _
  have hm := (continuous_fluctuation v (R j)).measurable.aemeasurable (μ := ν.toMeasure)
  rw [ProbabilityMeasure.toMeasure_map,integrable_map_measure hc.aestronglyMeasurable hm,
    integral_map hm hc.aestronglyMeasurable]
  exact ⟨(hc.comp (continuous_fluctuation v _)).integrable_of_hasCompactSupport
    (.of_compactSpace _),H he hv (hR j) f m⟩

theorem exists_fluctuation_limit_subseq_of_infrared (he : InfraredControl β ν) (hβ : 0 < β)
    (hv : magnetization ν = v) (hR : Tendsto R atTop atTop) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw N), StrictMono k ∧
      HasFieldLimit atTop (fun j => ν.map (fluctuation v (R (k j)))) μ := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hR.eventually
    (eventually_ge_atTop (⟨1,zero_lt_one⟩ : Scale)))
  have hshift (j : ℕ) : 1 ≤ (R (j+n)).val := hn _ (Nat.le_add_left _ _)
  have hm := uniform_fluctuation_moments_of_infrared he hβ hv (R := fun j => R (j+n)) hshift
  obtain ⟨k,μ,hk,hl⟩ := exists_fieldLimit_subseq _ _ (continuous_sampleSeminorm N) hm
  exact ⟨fun j => k j + n,μ,fun i j h => Nat.add_lt_add_right (hk h) n,hl⟩

theorem uniform_fluctuation_moments (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hv : magnetization ν = v) (hR : ∀ j, 1 ≤ (R j).val) :
    HasUniformEvenMoments (fun j => ν.map (fluctuation v (R j))) (sampleSeminorm N) :=
  uniform_fluctuation_moments_of_infrared (InfraredControl.of_ergodic he hβ) hβ hv hR

theorem exists_fluctuation_limit_subseq (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hv : magnetization ν = v) (hR : Tendsto R atTop atTop) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw N), StrictMono k ∧
      HasFieldLimit atTop (fun j => ν.map (fluctuation v (R (k j)))) μ :=
  exists_fluctuation_limit_subseq_of_infrared (InfraredControl.of_ergodic he hβ) hβ hv hR

theorem exists_ordered_limit_subseq (β : ℝ) (hβ : 0 < β)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (hν : IsErgodicGibbsState β ν)
    (m : ℝ) (e : Spin N) (hmag : magnetization ν = m • e.val) :
    ∃ F : Scale → SpinConfiguration N → Field N,
      (∀ r, IsFluctuation (m • e.val) r (F r)) ∧
      ∀ a : ℕ → Scale, Tendsto a atTop atTop →
        ∃ (k : ℕ → ℕ) (μ : FieldLaw N), StrictMono k ∧
          HasFieldLimit atTop (fun j => ν.map (F (a (k j)))) μ :=
  ⟨fluctuation (m • e.val),isFluctuation _,fun _ ha =>
    exists_fluctuation_limit_subseq hν hβ hmag ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
