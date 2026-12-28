module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Weighted

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Definition

/-! # Quadratic integrability of the chain before averaging over the measurement noise -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open Mesh.Grid
open scoped ENNReal

variable {I : Type} [Fintype I] {T : Table I} {ν μ : Law} {r p : ℕ}
    {M a B L : ℝ} {w : Weight I}



theorem mixed_two (hT : Regular ν r a B T) (ha : 0 < a) (hB : 1 ≤ B)
    (hμ : Input ν r μ) (n : ℕ) (i : Fin n → I) (b : Fin n → Posterior.Axis) :
    MemLp (fun p : SpinConfiguration 2 × (I × Fin 2 → ℝ) =>
      Posterior.mixed ν T.signal T.velocity (Mesh.Grid.report T p.1 p.2) n i b)
      2 (μ.toMeasure.prod (noise I)) := by
  let _ : Nonempty I := ⟨T.root⟩
  let Y := fun p : SpinConfiguration 2 × (I × Fin 2 → ℝ) => Mesh.Grid.report T p.1 p.2
  let G := fun p : SpinConfiguration 2 × (I × Fin 2 → ℝ) => Posterior.mixed ν T.signal T.velocity (Y p) n i b
  have hy : Measurable Y := Measurable.of_eval fun u =>
    ((hT.signal μ hμ u).measurable.comp measurable_fst).add
      ((measurable_pi_apply _).comp measurable_snd)
  have hg : Measurable G := (Posterior.measurable_mixed ν
    (fun u => (hT.signal ν (Or.inl rfl) u).measurable)
    (fun j v s => (hT.velocity j v s).measurable) n i b).comp hy
  let C := Posterior.mixedCost a B ^ 2 * (5 * dimension I)^6
  have hi := (((integrable_const (μ := μ.toMeasure.prod (noise I)) (1:ℝ)).add
    ((hT.signal_twelfth ha hμ).1.comp_fst (noise I))).add
    ((noise_integral I).1.comp_snd μ.toMeasure)).const_mul C
  refine (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    (hi.mono_nonneg (hg.pow_const _).aestronglyMeasurable
      (.of_forall fun _ => sq_nonneg _) (.of_forall fun p => ?_))
  have hs := Posterior.mixed_bound ha hB (hT.signal ν (Or.inl rfl)) hT.velocity (Y p) n i b
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) hs 2).trans ?_
  rw [mul_pow, ← pow_mul]
  unfold C
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (size_six (fun u => T.signal u p.1) p.2) (sq_nonneg _)

theorem chain_two (hT : Regular ν r a B T) (ha : 0 < a) (hB : 1 ≤ B)
    (hμ : Input ν r μ) (M : ℝ) (w : Weight I) (n : ℕ) :
    MemLp (fun p : SpinConfiguration 2 × (I × Fin 2 → ℝ) => chain ν M w T (Mesh.Grid.report T p.1 p.2) n)
      2 (μ.toMeasure.prod (noise I)) := by
  classical
  let V := fun (i : Fin n → I) (p : SpinConfiguration 2 × (I × Fin 2 → ℝ)) =>
    if Mesh.Grid.Included T M n i then
      ∑ b : Fin n → Posterior.Axis, w n i b * Posterior.mixed ν T.signal T.velocity
        (Mesh.Grid.report T p.1 p.2) n i b
    else 0
  have hv (i : Fin n → I) : MemLp (V i) 2 (μ.toMeasure.prod (noise I)) := by
    by_cases hi : Mesh.Grid.Included T M n i
    · simp only [V, hi, ite_true]
      exact memLp_finsetSum Finset.univ fun b _ =>
        (mixed_two hT ha hB hμ n i b).const_mul (w n i b)
    · simp only [V, hi, ite_false]
      exact memLp_const _
  have h := (memLp_finsetSum Finset.univ (fun i _ => hv i)).const_mul (n.factorial : ℝ)⁻¹
  exact h

theorem strain_two_of_input (hT : Regular ν r a B T) (ha : 0 < a) (hB : 1 ≤ B)
    (hμ : Input ν r μ) (M : ℝ) (w : Weight I) :
    MemLp (fun p : SpinConfiguration 2 × (I × Fin 2 → ℝ) => strain ν M w T (Mesh.Grid.report T p.1 p.2))
      2 (μ.toMeasure.prod (noise I)) :=
  (chain_two hT ha hB hμ M w 2).add (chain_two hT ha hB hμ M w 3)

theorem strain_two (hT : Regular ν r a B T) (ha : 0 < a) (hB : 1 ≤ B)
    (M : ℝ) (w : Weight I) :
    MemLp (fun p : SpinConfiguration 2 × (I × Fin 2 → ℝ) => strain ν M w T (Mesh.Grid.report T p.1 p.2))
      2 (ν.toMeasure.prod (noise I)) :=
  strain_two_of_input hT ha hB (Or.inl rfl) M w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
