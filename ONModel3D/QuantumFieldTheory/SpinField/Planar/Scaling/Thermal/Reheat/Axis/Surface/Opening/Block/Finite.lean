module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Finite.Loss

/-! Compare each mesh predictor with the limiting mean, including
rows whose limiting probability vanishes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Mesh

open Planar.Recovery
open Recovery.Block (Generates)
open Strong.Mesh (field loss)
open Opening.Block.Limit (moment)
open QFTInfra.Foundation
open Critical Filter MeasureTheory
open Cell (Row atom mean read)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {D : Set (Point 2)} {μ : FieldLaw 2} {b : ℕ → Cut}
    {ν : ℕ → ProbabilityMeasure Ω} {S : LatticeFamily}
    {z : ℕ → Spacing} {a : ℕ → Spacing} {j : ℕ} {Y : Field 2 → ℝ}

theorem finite (hS : IsRawField S) (h : Tendsto (fun i => law (ν i) S (fun _ => z i) (a i)) atTop (𝓝 μ))
    (hb : Generates D μ b) (hY : Continuous Y) (hy : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) (j : ℕ) :
    Tendsto (fun i =>
      let F := field S (fun _ => z i) (a i)
      ∫ σ, (mean (ν i) b j F (Y ∘ F) (read b j (F σ)) -
        Strong.Record.mean μ b j Y (read b j (F σ)))^2 ∂(ν i).toMeasure) atTop (𝓝 0) := by
  let g := Strong.Record.mean μ b j Y
  let A (i) := atom b j (field S (fun _ => z i) (a i))
  let δ (i) (r) := |(∫ σ in A i r, Y (field S (fun _ => z i) (a i) σ) ∂(ν i).toMeasure) -
    (ν i).toMeasure.real (A i r) * g r|
  have ht (r) : Tendsto (fun i => δ i r) atTop (𝓝 0) := by
    have hp := (Opening.Block.Limit.probability hS h hb r).mul_const (g r)
    have hv := ((moment hS h hb hY hy r).sub hp).abs
    simp only [g, Strong.Record.mean_mass, sub_self, abs_zero] at hv
    exact hv
  have hr : Tendsto (fun i => ∑ r, δ i r) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun r _ => ht r)
  refine squeeze_zero (fun i => integral_nonneg fun _ => sq_nonneg _) (fun i => ?_) hr
  have hf : Measurable (field S (fun _ => z i) (a i)) := (lattice_scaled hS (fun _ => z i) (a i)).1
  exact loss hf (fun σ => hy (field S (fun _ => z i) (a i) σ)) g (Strong.Record.mean_mem μ b j hy) b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Mesh
