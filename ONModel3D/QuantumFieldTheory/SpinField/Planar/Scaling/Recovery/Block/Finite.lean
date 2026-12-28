module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Finite.Loss

/-! # Replacing a mesh mean by the limiting mean on each row -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Mesh

open Strong.Mesh (field loss)
open Block.Limit (moment)
open QFTInfra.Foundation
open Critical Filter MeasureTheory Scaling
open Cell (Row atom mean read)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {D : Set (Point 2)} {ι : Type*} {l : Filter ι} {μ : FieldLaw 2} {b : ℕ → Cut}
    {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ι → Spacing} {j : ℕ} {Y : Field 2 → ℝ}

theorem finite (hS : IsRawField S) (h : Tendsto (fun i => law ν S z (a i)) l (𝓝 μ))
    (hb : Generates D μ b) (hY : Continuous Y) (hy : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) (j : ℕ) :
    Tendsto (fun i =>
      let F := field S z (a i)
      ∫ σ, (mean ν b j F (Y ∘ F) (read b j (F σ)) -
        Strong.Record.mean μ b j Y (read b j (F σ)))^2 ∂ν.toMeasure) l (𝓝 0) := by
  let g := Strong.Record.mean μ b j Y
  let A (i) := atom b j (field S z (a i))
  let δ (i) (r) := |(∫ σ in A i r, Y (field S z (a i) σ) ∂ν.toMeasure) -
    ν.toMeasure.real (A i r) * g r|
  have ht (r) : Tendsto (fun i => δ i r) l (𝓝 0) := by
    have hp := (Block.Limit.probability hS h hb r).mul_const (g r)
    have hv := ((moment hS h hb hY hy r).sub hp).abs
    simp only [g, Strong.Record.mean_mass, sub_self, abs_zero] at hv
    exact hv
  have hr : Tendsto (fun i => ∑ r, δ i r) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun r _ => ht r)
  refine squeeze_zero (fun i => integral_nonneg fun _ => sq_nonneg _) (fun i => ?_) hr
  have hf : Measurable (field S z (a i)) := (lattice_scaled hS z (a i)).1
  exact loss hf (fun σ => hy (field S z (a i) σ)) g (Strong.Record.mean_mem μ b j hy) b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Mesh
end
