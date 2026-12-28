module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Limit.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice

/-! Joint weak convergence of the field and any fixed initial record.
In particular every cell probability converges, including cells whose
limiting probability vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Limit

open Critical Filter MeasureTheory Scaling Cell
open scoped Topology

variable {ι : Type*} {l : Filter ι} {μ : FieldLaw 2} {b : ℕ → Cut}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ι → Spacing} {j : ℕ}

theorem field {M : ι → FieldLaw 2} (h : Tendsto M l (𝓝 μ)) (hb : Generates μ b)
    (j : ℕ) :
    Tendsto (fun i => (M i).map fun ω => (read b j ω,ω)) l
      (𝓝 (μ.map fun ω => (read b j ω,ω))) := by
  have e : μ.map id = μ := ProbabilityMeasure.toMeasure_injective Measure.map_id
  exact joint h continuous_id (e.symm ▸ hb : Generates (μ.map id) b) j

theorem lattice (hS : IsRawField S) (h : Tendsto (fun i => law ν S z (a i)) l (𝓝 μ))
    (hb : Generates μ b) (j : ℕ) :
    Tendsto (fun i => ν.map fun σ =>
        let ω := (z (a i)).val • S (a i) σ
        (read b j ω,ω)) l (𝓝 (μ.map fun ω => (read b j ω,ω))) := by
  refine (field h hb j).congr' (.of_forall fun i => ?_)
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.map_map ((measurable_read b j).prodMk measurable_id) (lattice_scaled hS z (a i)).1

theorem lattice_integral (hS : IsRawField S)
    (h : Tendsto (fun i => law ν S z (a i)) l (𝓝 μ)) (hb : Generates μ b)
    {f : Field 2 → ℝ} (hf : Measurable f)
    (ha : ∀ ω, 0 < weight b j ω → ContinuousAt f ω)
    {C : ℝ} (hc : 0 ≤ C) (hC : ∀ ω, ‖f ω‖ ≤ C) :
    Tendsto (fun i => ∫ σ, f ((z (a i)).val • S (a i) σ) ∂ν.toMeasure) l
      (𝓝 (∫ ω, f ω ∂μ.toMeasure)) := by
  refine (off_zero h (continuous_weight b j) (weight_nonneg b j)
    (weight_pos hb j) hf ha hc hC).congr' (.of_forall fun i => ?_)
  exact integral_map (lattice_scaled hS z (a i)).1.aemeasurable hf.aestronglyMeasurable

theorem weighted (hS : IsRawField S)
    (h : Tendsto (fun i => law ν S z (a i)) l (𝓝 μ)) (hb : Generates μ b)
    (g : Row j → ℝ) (f : BoundedContinuousFunction (Field 2) ℝ) :
    Tendsto (fun i => ∫ σ,
      let ω := (z (a i)).val • S (a i) σ
      g (read b j ω) * f ω ∂ν.toMeasure) l
      (𝓝 (∫ ω, g (read b j ω) * f ω ∂μ.toMeasure)) := by
  refine lattice_integral hS h hb (f := fun ω => g (read b j ω) * f ω) (j := j)
    (((measurable_of_finite g).comp (measurable_read b j)).mul f.continuous.measurable)
    ?_ (C := (∑ r, ‖g r‖) * ‖f‖) (by positivity) ?_
  · intro ω hw
    exact ((locally_constant hw).fun_comp g).continuousAt.mul f.continuous.continuousAt
  · intro ω
    rw [norm_mul]
    exact mul_le_mul (Finset.single_le_sum (f := fun r => ‖g r‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ _)) (f.norm_coe_le_norm ω)
      (norm_nonneg _) (by positivity)

theorem probability (hS : IsRawField S)
    (h : Tendsto (fun i => law ν S z (a i)) l (𝓝 μ)) (hb : Generates μ b) (r : Row j) :
    Tendsto (fun i => ν.toMeasure.real (atom b j (fun σ => (z (a i)).val • S (a i) σ) r))
      l (𝓝 (μ.toMeasure.real {ω | read b j ω = r})) := by
  let E := {ω | read b j ω = r}
  have he : MeasurableSet E := (measurable_read b j) (measurableSet_singleton r)
  have ht := lattice_integral hS h hb (j := j) (f := E.indicator 1)
    (measurable_const.indicator he) (by
      intro ω hw
      have ha : E.indicator (1 : Field 2 → ℝ) =ᶠ[𝓝 ω] fun _ => E.indicator 1 ω := by
        filter_upwards [locally_constant hw] with η hη
        simp only [E,Set.indicator,Set.mem_ofPred_eq,hη,Pi.one_apply]
      exact ha.continuousAt) zero_le_one (by
        intro ω
        by_cases hω : ω ∈ E <;> simp [hω])
  rw [integral_indicator_one he] at ht
  refine ht.congr' (.of_forall fun i => ?_)
  refine Eq.trans ?_ (integral_indicator_one (measurable_atom b j (lattice_scaled hS z (a i)).1 r))
  exact integral_congr_ae (.of_forall fun σ => by
    let F := fun τ => (z (a i)).val • S (a i) τ
    change E.indicator (1 : Field 2 → ℝ) (F σ) = (atom b j F r).indicator 1 σ
    by_cases hσ : F σ ∈ E
    · rw [Set.indicator_of_mem hσ,Set.indicator_of_mem (show σ ∈ atom b j F r from hσ)]
      rfl
    rw [Set.indicator_of_notMem hσ,Set.indicator_of_notMem (show σ ∉ atom b j F r from hσ)])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Limit
end
