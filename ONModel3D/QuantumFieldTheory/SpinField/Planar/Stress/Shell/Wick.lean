module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition.Continuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Wick.Kernel

/-!
# A separated fourth-order Wick estimate for the two real spin labels
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Pairing Scaling
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ : ℝ} {μ : FieldLaw 2} {S : LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

private theorem wick_le {C : Fin 4 → Fin 4 → ℝ} (hC : ∀ i j, 0 ≤ C i j)
    (l : Fin 4 → Fin 2) : wickSum (sameColor l C) ≤ wickSum C := by
  have hp (i j) : 0 ≤ sameColor l C i j :=
    by simp only [sameColor]; split <;> first | exact hC i j | exact le_rfl
  have hl (i j) : sameColor l C i j ≤ C i j :=
    by simp only [sameColor]; split <;> first | exact hC i j | exact le_rfl
  have ht (i j k t) := mul_le_mul (hl i j) (hl k t) (hp k t) (hC i j)
  exact add_le_add (add_le_add (ht _ _ _ _) (ht _ _ _ _)) (ht _ _ _ _)

/-- Drop the same-color restrictions after applying the full magnetic Wick bound. -/
theorem four_wick (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (l : Fin 4 → Fin 2) {x : Config 2 4} (hx : Function.Injective x) :
    |K 4 l x| ≤ wickSum (fun i j => radius (x i - x j) ^ (-2 * Δ)) := by
  obtain ⟨h₁, he⟩ := Insertion.Wick.kernel hν hS h l x hx
  rw [abs_of_nonneg h₁]
  rw [pairSum_four] at he
  exact he.trans (wick_le (fun _ _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _) l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
