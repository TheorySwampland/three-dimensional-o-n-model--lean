module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Finite.Atom

/-! # Weak limits at a fixed length of a regional magnetic record

Only the finitely many atom-free thresholds in the record can be
discontinuities. This also controls the masses of the null rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Limit

open Critical Filter MeasureTheory Scaling Cell QFTInfra.Foundation
open Recovery.Limit (weight weight_nonneg continuous_weight locally_constant off_zero)
open Strong.Mesh (field)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {D : Set (Point 2)} {ι : Type*} {l : Filter ι} {μ : FieldLaw 2} {b : ℕ → Cut}
    {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ι → Spacing} {j : ℕ} {Y : Field 2 → ℝ}

theorem weight_pos (hb : Generates D μ b) (j : ℕ) :
    ∀ᵐ ω ∂μ.toMeasure, 0 < Recovery.Limit.weight b j ω := by
  have h (i : ℕ) : ∀ᵐ ω ∂μ.toMeasure, ω (b i).test ≠ (b i).level := by
    rw [ae_iff]
    simpa only [not_not] using (hb.1 i).2
  filter_upwards [ae_all_iff.mpr h] with ω hw
  exact Finset.prod_pos fun i _ => abs_pos.mpr (sub_ne_zero.mpr (hw i.val))

theorem lattice_integral (hS : IsRawField S)
    (h : Tendsto (fun i => law ν S z (a i)) l (𝓝 μ)) (hb : Generates D μ b)
    {f : Field 2 → ℝ} (hf : Measurable f)
    (ha : ∀ ω, 0 < Recovery.Limit.weight b j ω → ContinuousAt f ω)
    {C : ℝ} (hc : 0 ≤ C) (hC : ∀ ω, ‖f ω‖ ≤ C) :
    Tendsto (fun i => ∫ σ, f ((z (a i)).val • S (a i) σ) ∂ν.toMeasure) l
      (𝓝 (∫ ω, f ω ∂μ.toMeasure)) := by
  refine (off_zero h (continuous_weight b j) (weight_nonneg b j)
    (weight_pos hb j) hf ha hc hC).congr' (.of_forall fun i => ?_)
  exact integral_map (lattice_scaled hS z (a i)).1.aemeasurable hf.aestronglyMeasurable

theorem moment (hS : IsRawField S) (h : Tendsto (fun i => law ν S z (a i)) l (𝓝 μ))
    (hb : Generates D μ b) (hY : Continuous Y) (hy : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1)
    (r : Row j) :
    Tendsto (fun i => ∫ σ in atom b j (field S z (a i)) r, Y (field S z (a i) σ)
        ∂ν.toMeasure) l (𝓝 (∫ ω in {ω | read b j ω = r}, Y ω ∂μ.toMeasure)) := by
  classical
  let U := {ω | read b j ω = r}
  have hu : MeasurableSet U := Cell.measurable_read b j (measurableSet_singleton r)
  have hc : ∀ ω, 0 < Recovery.Limit.weight b j ω → ContinuousAt (U.indicator Y) ω := by
    intro ω hw
    have he : U.indicator Y =ᶠ[𝓝 ω] fun η => if ω ∈ U then Y η else 0 := by
      filter_upwards [locally_constant hw] with η he
      simp only [U, Set.indicator, Set.mem_ofPred_eq, he]
    refine ContinuousAt.congr ?_ he.symm
    by_cases hω : ω ∈ U
    · simp only [ite_eq_left hω]
      exact hY.continuousAt
    simp only [ite_eq_right hω]
    exact continuousAt_const
  have ht := lattice_integral hS h hb (hY.measurable.indicator hu) hc zero_le_one
    (fun ω => show ‖U.indicator Y ω‖ ≤ (1:ℝ) from by
      by_cases hω : ω ∈ U
      · rw [Set.indicator_of_mem hω, Real.norm_eq_abs, abs_of_nonneg (hy ω).1]
        exact (hy ω).2
      simp [hω])
  rw [integral_indicator hu] at ht
  refine ht.congr' (.of_forall fun i => ?_)
  have hf : Measurable (field S z (a i)) := (lattice_scaled hS z (a i)).1
  dsimp only
  rw [← integral_indicator (Cell.measurable_atom b j hf r)]
  exact integral_congr_ae (.of_forall fun σ => by
    change U.indicator Y (field S z (a i) σ) = _
    by_cases hσ : field S z (a i) σ ∈ U
    · rw [Set.indicator_of_mem hσ, Set.indicator_of_mem (show σ ∈ atom b j (field S z (a i)) r
        from hσ)]
    rw [Set.indicator_of_notMem hσ,
      Set.indicator_of_notMem (show σ ∉ atom b j (field S z (a i)) r from hσ)])


theorem probability (hS : IsRawField S)
    (h : Tendsto (fun i => law ν S z (a i)) l (𝓝 μ)) (hb : Generates D μ b) (r : Row j) :
    Tendsto (fun i => ν.toMeasure.real (atom b j (field S z (a i)) r))
      l (𝓝 (μ.toMeasure.real {ω | read b j ω = r})) := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using
    moment hS h hb (Y := fun _ => 1) continuous_const (fun _ => ⟨zero_le_one,le_rfl⟩) r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Limit
end
