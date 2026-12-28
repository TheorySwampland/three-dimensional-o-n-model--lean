module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Proxy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Wick.Matching
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Limit

import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth

/-!
# A lattice Wick estimate for cell representatives

The coordinates may occupy a common cell. The pointwise bound on the
two-point function controls such pairs as long as the physical coordinates
are distinct. Each contraction is then charged to its two vertex weights.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translationSite)
open scoped Topology

open Pairing
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}

private theorem charge_edge {C u v d : ℝ} (hC : 0 < C) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hd : d ≤ u * v) : C * (1 + d) / 2 ≤ ((C + 1) * u) * ((C + 1) * v) := by
  have h := one_le_mul_of_one_le_of_one_le hu hv
  have he : 1 + d ≤ 2 * (u * v) := by linarith only [h, hd]
  have hc : C ≤ (C + 1) * (C + 1) :=
    (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left hC.le))
  calc
    _ ≤ C * (2 * (u * v)) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hC.le) zero_le_two
    _ = C * (u * v) := by ring
    _ ≤ ((C + 1) * (C + 1)) * (u * v) :=
      mul_le_mul_of_nonneg_right hc (zero_le_one.trans h)
    _ = _ := by ring

/-- An envelope for a moving configuration of arbitrary arity in the
given real magnetic unit. The constant is independent of the labels. -/
theorem spinMoment_weighted (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hp : 2 * Δ < p) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in (atBot : Filter Spacing),
      ∀ (l : Fin n → Fin 2) (X : Config 2 n), Function.Injective X →
      ∀ d : Fin n → ℝ, (∀ i, 1 ≤ d i) →
        (∀ i j, i < j → ‖X i - X j‖ ^ (-p) ≤ d i * d j) →
        |(z a).val ^ n * spinMoment ν l (translationSite a.val ∘ X)| ≤ C * ∏ i, d i := by
  obtain ⟨C, hC, h0⟩ := magnetic_dominated hν hS h hp
  refine ⟨((n : ℝ) + 1) ^ n * (C + 1) ^ n, by positivity, ?_⟩
  filter_upwards [h0] with a ha l X hx d hd he
  let x := translationSite a.val ∘ X
  let L := sameColor l (fun i j => twoPoint ν (x j - x i) / 2)
  have hn (i j : Fin n) : 0 ≤ L i j := by
    unfold L sameColor
    split
    · exact div_nonneg (Threshold.twoPoint_nonneg hν _) zero_le_two
    · exact le_rfl
  have hD (i : Fin n) : 0 ≤ (C+1) * d i :=
    mul_nonneg (by positivity) (zero_le_one.trans (hd i))
  have hb (i j : Fin n) (hij : i < j) :
      (z a).val * (z a).val * L i j ≤ ((C+1) * d i) * ((C+1) * d j) := by
    unfold L sameColor
    split
    · have hg := (le_abs_self _).trans (ha (X j) (X i) (hx.ne hij.ne.symm))
      rw [norm_sub_rev] at hg
      rw [← sq, ← mul_div_assoc]
      exact (div_le_div_of_nonneg_right hg zero_le_two).trans
        (charge_edge hC (hd i) (hd j) (he i j hij))
    · rw [mul_zero]
      exact mul_nonneg (hD i) (hD j)
  have hw := Insertion.Wick.weighted_pairs hn (fun _ => (z a).property.le) hD hb Finset.univ
  obtain ⟨hpos, hle⟩ := spinMoment_bound hν l x
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg (z a).property.le n) hpos)]
  refine (mul_le_mul_of_nonneg_left hle (pow_nonneg (z a).property.le n)).trans ?_
  simpa only [Finset.prod_mul_distrib, Fin.prod_const, Fintype.card_fin, mul_assoc] using hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
