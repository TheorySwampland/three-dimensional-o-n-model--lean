module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Smoothing.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! Cauchy-Schwarz on each cell after the stress is contracted with the
strain. Only the single-site quadratic moments are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Smoothing

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open ContactGrid QFTInfra.CFT
open Critical.Interaction hiding radius
open NonGaussian
open OrderedPhase.Wick (abs_integral_mul_le_sqrt)


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {b : Spacing} {f g : RealTest}

variable {Q : SpinConfiguration 2 → Tensor} {F G : Observable} {B : ℝ}

/-- Total variation of the tensor coefficients at one point. -/
def size (A : Tensor) : ℝ := ∑ i, ∑ j, |A i j|

theorem size_zero : size 0 = 0 := by simp [size]

theorem size_nonneg (A : Tensor) : 0 ≤ size A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The tensor is specified at the origin only. -/
def OriginBound (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Q : SpinConfiguration 2 → Tensor) (B : ℝ) : Prop :=
  ∀ i j : Fin 3, MemLp (fun σ => Q σ i j) 2 ν.toMeasure ∧
    Real.sqrt (∫ σ, (Q σ i j) ^ 2 ∂ν.toMeasure) ≤ B

theorem OriginBound.shift (h : OriginBound ν Q B) (hν : IsFreeBoundaryState betaChi ν)
    (x : Site) : OriginBound ν (Q ∘ QFTInfra.Lattice.MaximalCorrelation.translate x) B := by
  intro i j
  have hp := (Threshold.reflected hν).1.stationary x
  obtain ⟨hm, hb⟩ := h i j
  refine ⟨hm.comp_measurePreserving hp, ?_⟩
  have hi := hm.integrable_sq.aestronglyMeasurable
  rw [← hp.map_eq] at hi
  have he := integral_map hp.measurable.aemeasurable hi
  rw [hp.map_eq] at he
  exact (congrArg Real.sqrt he.symm).trans_le hb

private theorem entry_integrable (hq : OriginBound ν Q B) (hF : Continuous F) (i j : Fin 3) :
    Integrable (fun σ => Q σ i j * F σ) ν.toMeasure := by
  have h : MemLp F 2 ν.toMeasure := hF.memLp_of_hasCompactSupport (.of_compactSpace _)
  exact (hq i j).1.integrable_mul h

theorem OriginBound.contract (h : OriginBound ν Q B) (hF : Continuous F) (A : Tensor) :
    (∫ σ, contraction A (Q σ) * F σ ∂ν.toMeasure) =
      ∑ i, ∑ j, A i j * (∫ σ, Q σ i j * F σ ∂ν.toMeasure) := by
  have hi (i j) := (entry_integrable h hF i j).const_mul (A i j)
  simp only [contraction, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [integral_const_mul]

/-- Pairing the same microscopic tensor against two different magnetic
measurements costs the L² distance between them. -/
theorem OriginBound.error (h : OriginBound ν Q B) (hF : Continuous F) (hG : Continuous G)
    (A : Tensor) :
    |(∫ σ, contraction A (Q σ) * F σ ∂ν.toMeasure) -
      (∫ σ, contraction A (Q σ) * G σ ∂ν.toMeasure)| ≤
      size A * (B * Real.sqrt (∫ σ, (F σ - G σ) ^ 2 ∂ν.toMeasure)) := by
  rw [h.contract hF, h.contract hG]
  simp only [← Finset.sum_sub_distrib, ← mul_sub, size, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, ← integral_sub (entry_integrable h hF i j) (entry_integrable h hG i j)]
  simp only [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hi : Integrable (fun σ => (F σ - G σ) ^ 2) ν.toMeasure :=
    ((hF.sub hG).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  exact (abs_integral_mul_le_sqrt (g := fun σ => F σ - G σ)
    (h i j).1.integrable_sq hi).trans
    (mul_le_mul_of_nonneg_right (h i j).2 (Real.sqrt_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Smoothing
end
