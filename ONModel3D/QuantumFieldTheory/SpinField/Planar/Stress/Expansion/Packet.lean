module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Expansion.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable

/-!
# Exact expansion of a pair of fixed stencils

Apply a site map to the first pair only. The two signed cubic powers
then cancel and each term carries precisely four magnetic units.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical QFTInfra.Foundation
open Critical.Interaction hiding radius
open Insertion.Radial (Index color dir)

open MeasureTheory
open scoped InnerProductSpace

def endpoint (R : ℕ+) (i : Index) : Site := offset R.val i.1 i.2.1

def packetSites (R : ℕ+) (f : Site → Site) (i j : Index) : Fin 4 → Site :=
  ![f (endpoint R i), f (-endpoint R i), endpoint R j, -endpoint R j]

def packetLabels (i j : Index) : Fin 4 → Fin 2 := ![color i, color i, color j, color j]

variable (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+) (A : Tensor)

private theorem packet_single (σ : SpinConfiguration 2) :
    (-(R.val : ℝ) ^ 3) * template Δ B z R A σ =
      ∑ i : Index, Insertion.Radial.coefficient Δ B (Real.sqrt 2) A i *
        ((z (inverseWidth R)).val ^ 2 * (σ (endpoint R i)).val (color i) *
          (σ (-endpoint R i)).val (color i)) := by
  have hr : (R.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr R.pos.ne'
  have he : Real.sqrt 2 * (inverseWidth R).val * R.val = Real.sqrt 2 := by
    change Real.sqrt 2 * (R.val : ℝ)⁻¹ * R.val = Real.sqrt 2
    rw [mul_assoc, inv_mul_cancel₀ hr, mul_one]
  rw [template, ← mul_assoc, neg_mul_neg, inv_pow, mul_inv_cancel₀ (pow_ne_zero 3 hr), one_mul]
  simp only [stress, he, zero_add, zero_sub, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Pi.star_apply, star_trivial, Fintype.sum_prod_type, Insertion.Radial.coefficient,
    Insertion.Radial.amplitude, color, endpoint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  ring

private theorem packet_product (f : Site → Site) (σ : SpinConfiguration 2) :
    (R.val : ℝ) ^ 6 *
      (template Δ B z R A σ * template Δ B z R A (σ ∘ f)) =
      ∑ i : Index, ∑ j : Index,
        Insertion.Radial.coefficient Δ B (Real.sqrt 2) A i *
          Insertion.Radial.coefficient Δ B (Real.sqrt 2) A j *
            ((z (inverseWidth R)).val ^ 4 * ∏ p, (σ (packetSites R f i j p)).val
              (packetLabels i j p)) := by
  rw [show (R.val : ℝ) ^ 6 = (-(R.val : ℝ) ^ 3) * (-(R.val : ℝ) ^ 3) by ring,
    mul_comm (template Δ B z R A σ), mul_mul_mul_comm, packet_single, packet_single,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Fin.prod_univ_succ, packetLabels, packetSites]
  ring

/-- The first pair is pulled back by any prescribed map of the lattice.
No independence, symmetry or support hypothesis on the probability is needed. -/
theorem packet_integral (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : Site → Site) :
    (R.val : ℝ) ^ 6 *
      (∫ σ, template Δ B z R A σ * template Δ B z R A (σ ∘ f) ∂ν.toMeasure) =
      ∑ i : Index, ∑ j : Index,
        Insertion.Radial.coefficient Δ B (Real.sqrt 2) A i *
          Insertion.Radial.coefficient Δ B (Real.sqrt 2) A j *
            ((z (inverseWidth R)).val ^ 4 * spinMoment ν (packetLabels i j) (packetSites R f i j)) := by
  have hf (i j : Index) := ((continuous_spinProduct (N := 2)
    (packetLabels i j) (packetSites R f i j)).integrable_of_hasCompactSupport
      (μ := ν.toMeasure) (.of_compactSpace _)).const_mul ((z (inverseWidth R)).val ^ 4)
  rw [← integral_const_mul]
  simp only [packet_product]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hf i j).const_mul _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (hf i j).const_mul _)]
  simp only [spinMoment, integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
