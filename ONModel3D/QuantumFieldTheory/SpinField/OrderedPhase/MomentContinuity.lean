module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Moving
import Mathlib.Topology.Sequences

/-! Continuity in vector Schwartz tests follows by applying moving-test
convergence along scales chosen separately for each test in a converging
sequence. The scale indices only need to tend to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R : ℕ → Scale} {μ : FieldLaw N}

theorem continuous_mixedMoment (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ)
    (n : ℕ) : Continuous (fun f : Fin n → SpinTest N => mixedMoment μ f) := by
  refine continuous_iff_seqContinuous.mpr ?_
  intro f g hf
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let ρ (j : ℕ) := ν.map (fluctuation (magnetization ν) (R j))
  have hi (j : ℕ) : ∃ k ≥ j, dist (mixedMoment (ρ k) (f j)) (mixedMoment μ (f j)) < ε / 2 :=
    ((eventually_ge_atTop j).and
      (Metric.tendsto_nhds.mp (hl.2 n (f j)).2.2 _ (half_pos hε))).exists
  choose k hk hd using hi
  have ht : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hl' : HasFieldLimit atTop (fun j => ρ (k j)) μ :=
    ⟨hl.1.comp ht, fun m u =>
      ⟨(hl.2 m u).1, fun j => (hl.2 m u).2.1 (k j), (hl.2 m u).2.2.comp ht⟩⟩
  have hm := tendsto_mixedMoment_moving he hβ rfl (hR.comp ht) hl'
    (f := f) (g := g) (tendsto_pi_nhds.mp hf)
  filter_upwards [Metric.tendsto_nhds.mp hm _ (half_pos hε)] with j hj
  exact (dist_triangle_left _ _ (mixedMoment (ρ (k j)) (f j))).trans_lt
    ((add_lt_add (hd j) hj).trans_eq (add_halves ε))

theorem continuous_field_pair (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ) :
    Continuous (fun p : SpinTest N × SpinTest N => ∫ ω, ω p.1 * ω p.2 ∂μ.toMeasure) := by
  have hc : Continuous (fun p : SpinTest N × SpinTest N => ![p.1,p.2]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  simpa only [Function.comp_def, mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] using (continuous_mixedMoment he hβ hR hl 2).comp hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
