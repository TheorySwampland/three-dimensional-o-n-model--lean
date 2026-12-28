module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Collision

/-! # Positive comparison for an arbitrary signed magnetic sum -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology

namespace Approximation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ C δ ε : ℝ}
    {k A d r n : ℕ}

variable {Y : Finset (Fin k → Site)} {p : (Fin k → Site) → ℝ}
    {f : Fin k → RealTest} {b : Spacing}

def row (l : Fin k → Fin 2) (Y : Finset (Fin k → Site)) (p : (Fin k → Site) → ℝ) :
    Observable :=
  fun σ => ∑ x ∈ Y, p x * ∏ i, (σ (x i)).val (l i)

theorem row_eq (z : Spacing → Spacing) (b : Spacing) (l : Fin k → Fin 2)
    (Y : Finset (Fin k → Site)) (p : (Fin k → Site) → ℝ) :
    row l Y p = polynomial z b l Y (fun x => p x / (z b).val^k) := by
  funext σ
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [spinWord, Finset.prod_mul_distrib, Fin.prod_const, ← mul_assoc,
    div_mul_cancel₀ _ (pow_pos (z b).property k).ne']

theorem signed_square (hν : IsFreeBoundaryState betaChi ν) (z : Spacing → Spacing)
    (b : Spacing) (l : Fin k → Fin 2) (Y : Finset (Fin k → Site)) (p : (Fin k → Site) → ℝ) :
    (∫ σ, polynomial z b l Y p σ ^ 2 ∂ν.toMeasure) ≤
      ∫ σ, polynomial z b l Y (fun x => |p x|) σ ^ 2 ∂ν.toMeasure := by
  rw [polynomial_square, polynomial_square]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  exact mul_le_mul_of_nonneg_right
    ((le_abs_self (p u * p v)).trans_eq (abs_mul _ _))
    (spinKernel_nonneg (Mesh.input_of_free hν).positive z b _ _)

theorem row_le_grid (hν : IsFreeBoundaryState betaChi ν) (l : Fin k → Fin 2)
    (n : ℕ) (hf : ∀ i, HasCompactSupport ⇑(f i)) (hg : ∀ i x, 0 ≤ f i x)
    (hp : ∀ x ∈ Y, |p x| ≤ (b.val ^ 3 * (z b).val)^k * magneticWeight f (position b ∘ x))
    (hm : ∀ x ∈ Y, pairMask k n (position b ∘ x) = 0) :
    (∫ σ, |row l Y p σ|^2 ∂ν.toMeasure) ≤
      spinGrid ν z b (Fin.append l l) (Fin.append f f) (fun v => 1 - pairMask (k+k) n v) := by
  rw [row_eq z b]
  simp only [sq_abs]
  refine (signed_square hν _ _ _ _ _).trans (polynomial_square_le
    (Mesh.input_of_free hν).positive z l n hf hg ?_)
  intro x hx
  rw [abs_div, abs_of_pos (pow_pos (z b).property _), div_le_iff₀ (pow_pos (z b).property _),
    hm x hx, sub_zero, one_mul]
  refine (hp x hx).trans_eq ?_
  rw [mul_pow, ← pow_mul]
  ring

theorem coefficient (hC : 0 ≤ C) {x : Fin k → Site}
    (hp : |p x| ≤ (C * Report.scale z r)^k)
    (hf : ∀ i, C ≤ f i (position (mesh r) (x i))) :
    |p x| ≤ (Report.scale z r)^k * magneticWeight f (position (mesh r) ∘ x) := by
  rw [mul_pow, mul_comm] at hp
  refine hp.trans (mul_le_mul_of_nonneg_left ?_ (pow_pos (Report.scale_pos _ _) k).le)
  rw [← Fin.prod_const k, magneticWeight]
  exact Finset.prod_le_prod₀ (fun _ _ => hC) fun i _ => hf i

end Approximation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
