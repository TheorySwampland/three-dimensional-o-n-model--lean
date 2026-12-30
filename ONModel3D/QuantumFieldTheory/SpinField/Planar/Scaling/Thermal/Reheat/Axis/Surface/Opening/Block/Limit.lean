module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Limit

/-! Weak convergence of each fixed magnetic row along the actual
thermal meshes and lattice laws. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Limit

open Planar.Recovery
open Recovery.Block (Generates Contains Inside)
open Critical Filter MeasureTheory Cell QFTInfra.Foundation
open Recovery.Limit (weight weight_nonneg continuous_weight locally_constant off_zero)
open Strong.Mesh (field)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {D : Set (Point 2)} {μ : FieldLaw 2} {b : ℕ → Cut}
    {ν : ℕ → ProbabilityMeasure Ω} {S : LatticeFamily}
    {z : ℕ → Spacing} {a : ℕ → Spacing} {j : ℕ} {Y : Field 2 → ℝ}

theorem lattice_integral (hS : IsRawField S)
    (h : Tendsto (fun i => law (ν i) S (fun _ => z i) (a i)) atTop (𝓝 μ)) (hb : Generates D μ b)
    {f : Field 2 → ℝ} (hf : Measurable f)
    (ha : ∀ ω, 0 < Recovery.Limit.weight b j ω → ContinuousAt f ω)
    {C : ℝ} (hc : 0 ≤ C) (hC : ∀ ω, ‖f ω‖ ≤ C) :
    Tendsto (fun i => ∫ σ, f ((z i).val • S (a i) σ) ∂(ν i).toMeasure) atTop
      (𝓝 (∫ ω, f ω ∂μ.toMeasure)) := by
  refine (off_zero h (continuous_weight b j) (weight_nonneg b j)
    (Recovery.Block.Limit.weight_pos hb j) hf ha hc hC).congr' (.of_forall fun i => ?_)
  exact integral_map (lattice_scaled hS (fun _ => z i) (a i)).1.aemeasurable hf.aestronglyMeasurable

theorem moment (hS : IsRawField S) (h : Tendsto (fun i => law (ν i) S (fun _ => z i) (a i)) atTop (𝓝 μ))
    (hb : Generates D μ b) (hY : Continuous Y) (hy : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1)
    (r : Row j) :
    Tendsto (fun i => ∫ σ in atom b j (field S (fun _ => z i) (a i)) r, Y (field S (fun _ => z i) (a i) σ)
        ∂(ν i).toMeasure) atTop (𝓝 (∫ ω in {ω | read b j ω = r}, Y ω ∂μ.toMeasure)) := by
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
  have hf : Measurable (field S (fun _ => z i) (a i)) := (lattice_scaled hS (fun _ => z i) (a i)).1
  dsimp only
  rw [← integral_indicator (Cell.measurable_atom b j hf r)]
  exact integral_congr_ae (.of_forall fun σ => by
    change U.indicator Y (field S (fun _ => z i) (a i) σ) = _
    by_cases hσ : field S (fun _ => z i) (a i) σ ∈ U
    · rw [Set.indicator_of_mem hσ, Set.indicator_of_mem (show σ ∈ atom b j (field S (fun _ => z i) (a i)) r
        from hσ)]
    rw [Set.indicator_of_notMem hσ,
      Set.indicator_of_notMem (show σ ∉ atom b j (field S (fun _ => z i) (a i)) r from hσ)])


theorem probability (hS : IsRawField S)
    (h : Tendsto (fun i => law (ν i) S (fun _ => z i) (a i)) atTop (𝓝 μ)) (hb : Generates D μ b) (r : Row j) :
    Tendsto (fun i => (ν i).toMeasure.real (atom b j (field S (fun _ => z i) (a i)) r))
      atTop (𝓝 (μ.toMeasure.real {ω | read b j ω = r})) := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using
    moment hS h hb (Y := fun _ => 1) continuous_const (fun _ => ⟨zero_le_one,le_rfl⟩) r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Limit
