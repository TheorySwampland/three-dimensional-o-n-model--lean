module

public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Travel
public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Gap
import Mathlib.Tactic

/-! Averaging the fourth-moment distances over translated copies of a block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks

open Finset MeasureTheory Filter
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)
open QuantumFieldTheory.SpinField.Critical
open PhaseDiagram
open scoped InnerProductSpace Topology

open PhaseDiagram.Periodic (blockMean continuous_blockMean)

variable {N : ℕ+} {X : Type} [AddCommGroup X] [Fintype X]
    {ρ : ProbabilityMeasure (PeriodicConfig N X)} {B : Finset X} {c : Fin N}

theorem gap_average {I : Type} {A : Finset I} (hA : A.Nonempty)
    (d : I → X) {F : PeriodicConfig N X → SpinSpace N}
    (he : ∀ σ, F σ = (A.card : ℝ)⁻¹ • ∑ i ∈ A, blockMean B (torusShift (d i) σ))
    {b : ℝ} (hb : ∀ i ∈ A, travel ρ c B (d i) ≤ b) :
    lpNorm (fun σ => blockMean B σ c - F σ c) 4 ρ.toMeasure ≤ b := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  let f (i : I) (σ : PeriodicConfig N X) := blockMean B σ c - blockMean B (torusShift (d i) σ) c
  have hi (i : I) (_ : i ∈ A) : Continuous (f i) :=
    (continuous_average c B).sub ((continuous_average c B).comp (continuous_torusShift N (d i)))
  have hh : (fun σ => blockMean B σ c - F σ c) =
      (fun σ => (∑ i ∈ A, f i σ) / A.card) := by
    funext σ
    have hm : (∑ i ∈ A, blockMean B (torusShift (d i) σ)) c =
        ∑ i ∈ A, blockMean B (torusShift (d i) σ) c :=
      map_sum (EuclideanSpace.proj c : SpinSpace N →L[ℝ] ℝ)
        (fun i => blockMean B (torusShift (d i) σ)) A
    simp only [f, he, PiLp.smul_apply, smul_eq_mul, hm, sum_sub_distrib, sum_const, nsmul_eq_mul]
    field_simp
  rw [hh]
  exact fourth_average hA f hi hb

theorem gap_le (hB : B.Nonempty) {b : ℝ} (hb : ∀ x, travel ρ c B x ≤ b) :
    gap ρ c B ≤ b :=
  gap_average univ_nonempty id (Typical.whole_identity hB) (fun i _ => hb i)

theorem gap_add {B' : Finset X} {I : Type} {A : Finset I} (hA : A.Nonempty)
    (d : I → X)
    (he : ∀ σ : PeriodicConfig N X,
      blockMean B' σ = (A.card : ℝ)⁻¹ • ∑ i ∈ A, blockMean B (torusShift (d i) σ))
    {b : ℝ} (hb : ∀ i ∈ A, travel ρ c B (d i) ≤ b) :
    gap ρ c B ≤ b + gap ρ c B' :=
  (fourth_distance ρ.toMeasure (continuous_average c B) (continuous_average c B')
    (fun σ => torusMean σ c)).trans (add_le_add (gap_average hA d he hb) le_rfl)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
