module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Coupling.Convergence.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice

/-! At fixed record length the discrepancy is continuous away from
the finite set of thresholds. Its expectation therefore converges
under the given lattice laws. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Coupling.Convergence

open Critical Filter MeasureTheory Scaling QFTInfra.Foundation
open Strong.Mesh (field)
open Cell (read)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {ν : ProbabilityMeasure Ω}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {b : ℕ → Cut} {Y : Field 2 → ℝ}

theorem lattice (hS : IsRawField S)
    (h : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hb : Generates Set.univ μ b)
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = ν.toMeasure)
    (hy : Continuous Y) (hY : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) (j : ℕ) :
    Tendsto (fun n => ∫ ξ, error μ b Y j (field S z (a n) (π n ξ)) ∂ρ)
      atTop (𝓝 (∫ ω, error μ b Y j ω ∂μ.toMeasure)) := by
  have hm := measurable_error μ b hy.measurable j
  have hc (ω : Field 2) (hw : 0 < Recovery.Limit.weight b j ω) :
      ContinuousAt (error μ b Y j) ω := by
    let t := Strong.Record.mean μ b j Y (read b j ω)
    have ht : ContinuousAt (fun η => |Y η - t|) ω :=
      (hy.continuousAt.sub continuousAt_const).abs
    refine ht.congr ?_
    filter_upwards [Recovery.Limit.locally_constant hw] with η he
    simp only [error,he,t]
  refine (Block.Limit.lattice_integral hS h hb hm hc zero_le_one
    (error_bound μ b hY j)).congr' (.of_forall fun n => ?_)
  have hF : Measurable (field S z (a n)) := (lattice_scaled hS z (a n)).1
  have he := integral_map (μ := ρ) (hp n).aemeasurable (hm.comp hF).aestronglyMeasurable
  rw [hl n] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Coupling.Convergence
