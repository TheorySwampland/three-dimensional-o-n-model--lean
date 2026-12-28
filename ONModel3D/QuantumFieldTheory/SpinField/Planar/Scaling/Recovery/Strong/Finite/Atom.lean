module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Basic
import Mathlib.Tactic.Linarith

/-! Convergence of unnormalized moments on a magnetic atom.
There is no lower bound on the limiting probability of the atom. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Mesh

open Critical Filter MeasureTheory Scaling
open Cell (Row atom mean read)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ι : Type*} {l : Filter ι} {μ : FieldLaw 2} {b : ℕ → Cut}
    {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ι → Spacing} {j : ℕ} {Y : Field 2 → ℝ}

def field (S : LatticeFamily) (z : Spacing → Spacing) (t : Spacing) (σ : Ω) : Field 2 :=
  (z t).val • S t σ

theorem moment (hS : IsRawField S) (h : Tendsto (fun i => law ν S z (a i)) l (𝓝 μ))
    (hb : Generates μ b) (hY : Continuous Y) (hy : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1)
    (r : Row j) :
    Tendsto (fun i => ∫ σ in atom b j (field S z (a i)) r, Y (field S z (a i) σ)
        ∂ν.toMeasure) l (𝓝 (∫ ω in {ω | read b j ω = r}, Y ω ∂μ.toMeasure)) := by
  classical
  let U := {ω | read b j ω = r}
  have hu : MeasurableSet U := Cell.measurable_read b j (measurableSet_singleton r)
  have hc : ∀ ω, 0 < Limit.weight b j ω → ContinuousAt (U.indicator Y) ω := by
    intro ω hw
    have he : U.indicator Y =ᶠ[𝓝 ω] fun η => if ω ∈ U then Y η else 0 := by
      filter_upwards [Limit.locally_constant hw] with η he
      simp only [U, Set.indicator, Set.mem_ofPred_eq, he]
    refine ContinuousAt.congr ?_ he.symm
    by_cases hω : ω ∈ U
    · simp only [ite_eq_left hω]
      exact hY.continuousAt
    simp only [ite_eq_right hω]
    exact continuousAt_const
  have ht := Limit.lattice_integral hS h hb (hY.measurable.indicator hu) hc zero_le_one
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Mesh
end
