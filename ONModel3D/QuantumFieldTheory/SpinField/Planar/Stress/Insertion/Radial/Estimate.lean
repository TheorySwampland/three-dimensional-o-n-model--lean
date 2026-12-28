module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Positive
import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Radial

/-! Radial Cauchy–Schwarz for a finite signed superposition of magnetic pairs. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

def response (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (a : ι → Word) (c : ι → ℝ)
    (b : Word) : ℝ := ∑ i, c i * pairing G Δ (a i) b

def product (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (a : ι → Word) (c : ι → ℝ)
    (b : κ → Word) (d : κ → ℝ) : ℝ :=
  ∑ i, ∑ j, c i * d j * pairing G Δ (a i) (b j)

theorem response_sq_le (hc : G.IsConformal (fun _ => Δ)) (a : ι → Word) (c : ι → ℝ)
    (b : Word) :
    response G Δ a c b ^ 2 ≤ product G Δ a c a c * pairing G Δ b b := by
  have hq (t : ℝ) : 0 ≤ pairing G Δ b b * (t * t) +
      (2 * response G Δ a c b) * t + product G Δ a c a c := by
    have hp := pairing_nonneg hc (fun i : Option ι => i.elim b a)
      (fun i => i.elim t c)
    simp only [Fintype.sum_option, Option.elim, Finset.sum_add_distrib,
      pairing_symm hc b (a _), mul_comm _ t, mul_assoc t, ← Finset.mul_sum] at hp
    unfold product response
    linarith only [hp]
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  linarith only [hd]

theorem self_nonneg (hc : G.IsConformal (fun _ => Δ)) (b : Word) :
    0 ≤ pairing G Δ b b := by
  simpa using pairing_nonneg hc (fun _ : Fin 1 => b) (fun _ => 1)

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
