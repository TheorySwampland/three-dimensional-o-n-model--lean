module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Semigroup

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! Algebraic generators on the common dense domain. The commutator is
a bilinear identity in finite word combinations. -/

section
variable (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)

def D₀ : Raw →ₗ[ℝ] Space G Δ := lin (Word.D G Δ)
def P₀ (i : Fin 3) : Raw →ₗ[ℝ] Space G Δ := lin (Word.P G Δ i)
def K₀ (i : Fin 3) : Raw →ₗ[ℝ] Space G Δ := lin (Word.K G Δ i)
def M₀ (i j : Fin 3) : Raw →ₗ[ℝ] Space G Δ := lin (Word.M G Δ i j)
def X₀ (i : Fin 3) : Raw →ₗ[ℝ] Space G Δ := P₀ G Δ i + K₀ G Δ i

theorem X₀_apply (i : Fin 3) (p : Raw) : X₀ G Δ i p = P₀ G Δ i p + K₀ G Δ i p := rfl

end

theorem raw_single (x : Word) (c : ℝ) : Finsupp.single x c = c • raw x := by
  rw [raw, Finsupp.smul_single, smul_eq_mul, mul_one]


variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t : ℝ}

theorem gram₀ (hc : G.IsConformal (fun _ => Δ)) (p q : Raw) (i j : Fin 3) :
    ⟪P₀ G Δ i p, P₀ G Δ j q⟫_ℝ = ⟪K₀ G Δ j p, K₀ G Δ i q⟫_ℝ +
      (if i = j then 2 else 0) * ⟪lift G Δ p, D₀ G Δ q⟫_ℝ -
      2 * ⟪lift G Δ p, M₀ G Δ i j q⟫_ℝ := by

  have he (x y : Word) :
      ⟪Word.P G Δ i x, Word.P G Δ j y⟫_ℝ =
        ⟪Word.K G Δ j x, Word.K G Δ i y⟫_ℝ +
        (if i = j then 2 else 0) * ⟪vector G Δ x, Word.D G Δ y⟫_ℝ -
        2 * ⟪vector G Δ x, Word.M G Δ i j y⟫_ℝ := by
    rw [vector_eq_state, ite_mul, zero_mul]
    exact gram_P hc x.label x.good y.label y.good i j
  simp only [P₀, K₀, D₀, M₀, ← lin_vector, lin_combine, inner_combine, he,
    mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
    mul_assoc, mul_left_comm]

theorem adjoint₀ (hc : G.IsConformal (fun _ => Δ)) (p q : Raw) (i : Fin 3) :
    ⟪P₀ G Δ i p, lift G Δ q⟫_ℝ = ⟪lift G Δ p, K₀ G Δ i q⟫_ℝ := by
  have he (x y : Word) :
      ⟪Word.P G Δ i x, vector G Δ y⟫_ℝ = ⟪vector G Δ x, Word.K G Δ i y⟫_ℝ := by
    rw [vector_eq_state, vector_eq_state]
    exact adjoint hc x.label x.good y.label y.good i
  simp only [P₀,K₀,← lin_vector,lin_combine,inner_combine,he]

theorem adjoint₀' (hc : G.IsConformal (fun _ => Δ)) (p q : Raw) (i : Fin 3) :
    ⟪K₀ G Δ i p, lift G Δ q⟫_ℝ = ⟪lift G Δ p, P₀ G Δ i q⟫_ℝ := by
  rw [real_inner_comm, ← adjoint₀ hc q p, real_inner_comm]

theorem X₀_symm (hc : G.IsConformal (fun _ => Δ)) (p q : Raw) (i : Fin 3) :
    ⟪lift G Δ p, X₀ G Δ i q⟫_ℝ = ⟪lift G Δ q, X₀ G Δ i p⟫_ℝ := by
  rw [real_inner_comm, X₀_apply, inner_add_left, adjoint₀ hc, adjoint₀' hc,
    X₀_apply, inner_add_right, add_comm]

theorem D₀_nonneg (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ) (p : Raw) :
    0 ≤ ⟪lift G Δ p, D₀ G Δ p⟫_ℝ := by
  rw [← lin_vector, D₀, lin_combine, lin_combine]
  exact dilation_nonneg hc hb _ _

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
