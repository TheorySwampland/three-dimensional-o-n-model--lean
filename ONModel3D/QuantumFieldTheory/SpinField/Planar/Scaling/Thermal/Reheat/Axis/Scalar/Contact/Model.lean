module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Response
import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import Mathlib.Tactic.Linarith

/-! A covariant local vector reads the linear relay model by its
aligned-boundary mean, with a bound from its second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Exterior
open Equator.Window.Ramp.Budget.Trial

variable {β B L : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {D A : Finset Site}
    {G : SpinConfiguration 2 → SpinSpace 2} {i : Fin 2} {g : Pattern 2 A → ℝ}

private theorem component_centered (hν : IsFreeBoundaryState β ν)
    (hG : Continuous G) (hcov : Relay.Covariant G) (i : Fin 2) :
    (∫ σ, G σ i ∂ν.toMeasure) = 0 := by
  let U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 := LinearIsometryEquiv.neg ℝ
  let f (σ : SpinConfiguration 2) := G σ i
  have hf : Continuous f := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hG
  let m (μ : ProbabilityMeasure (SpinConfiguration 2)) := ∫ σ, f σ ∂μ.toMeasure
  have he : m (rotateLaw U ν) = m ν := congrArg m (rotate_free U hν)
  unfold m rotateLaw at he
  erw [ProbabilityMeasure.toMeasure_map, integral_map
    (rotateConfig U).measurable.aemeasurable hf.aestronglyMeasurable] at he
  have hneg (σ : SpinConfiguration 2) : f (rotateConfig U σ) = -f σ := by
    change G (rotateConfig U σ) i = -G σ i
    rw [hcov U]
    rfl
  simp only [hneg, integral_neg] at he
  change (∫ σ, f σ ∂ν.toMeasure) = 0
  linarith only [he]

private theorem wire_read (hν : ResamplesWindow β A ν) (hA : A ⊆ D)
    (hG : Continuous G) (hcov : Relay.Covariant G) (hg : Continuous g)
    (hread : ∀ σ, g (read A σ) = G σ i) (j : Fin 2) :
    (∫ x, g x * Relay.wire β ν D A x j ∂Relay.base ν A) =
      if j = i then Relay.alignedMean β D G else 0 := by
  rw [Relay.integral_wire hν hA hg]
  simp only [hread]
  exact Relay.entry_eq β D hG hcov j i

theorem model_integral (hν : IsFreeBoundaryState β ν) (hA : A ⊆ D)
    (hG : Continuous G) (hcov : Relay.Covariant G) (hg : Continuous g)
    (hread : ∀ σ, g (read A σ) = G σ i) (v : Fin 2 → ℝ) :
    (∫ x, g x * Relay.model β ν D A v x ∂Relay.base ν A) =
      Relay.alignedMean β D G * v i := by
  have hz : (∫ x, g x ∂Relay.base ν A) = 0 := by
    rw [Relay.base, integral_map (continuous_read _).measurable.aemeasurable hg.aestronglyMeasurable]
    simp only [hread]
    exact component_centered hν hG hcov i
  have he (j : Fin 2) :=
    wire_read (resamplesWindow_of_gibbs (free_isGibbs hν) A) hA hG hcov hg hread j
  rw [Relay.model_integral _ _ _ _ _ hg, hz]
  simp [he, ite_mul]

theorem alignedMean_bound (hν : IsFreeBoundaryState β ν) (hA : A ⊆ D)
    (hG : Continuous G) (hcov : Relay.Covariant G) (hg : Continuous g)
    (hread : ∀ σ, g (read A σ) = G σ i) (hw : ∀ x, |Relay.wire β ν D A x i| ≤ B)
    (hg2 : (∫ x, g x^2 ∂Relay.base ν A) ≤ L^2) (hL : 0 ≤ L) :
    |Relay.alignedMean β D G| ≤ B*L := by
  have he := wire_read (resamplesWindow_of_gibbs (free_isGibbs hν) A) hA hG hcov hg hread i
  rw [ite_eq_left rfl] at he
  have hB : 0 ≤ B := (abs_nonneg _).trans (hw (fun _ => XY.axis))
  have : IsProbabilityMeasure (Relay.base ν A) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_read A).measurable.aemeasurable).mpr
      inferInstance
  let w (x : Pattern 2 A) := Relay.wire β ν D A x i
  have hwi : Integrable (fun x => w x^2) (Relay.base ν A) :=
    ((Relay.continuous_wire β ν D A i).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hgi : Integrable (fun x => g x^2) (Relay.base ν A) :=
    (hg.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hw2 : (∫ x, w x^2 ∂Relay.base ν A) ≤ B^2 := by
    refine (integral_mono hwi (integrable_const (B^2)) fun x => ?_).trans_eq (by simp)
    rw [← sq_abs (w x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hw x) 2
  rw [← he]
  refine (OrderedPhase.Wick.abs_integral_mul_le_sqrt hgi hwi).trans ?_
  calc
    _ ≤ L*B := mul_le_mul ((Real.sqrt_le_sqrt hg2).trans_eq (Real.sqrt_sq hL))
      ((Real.sqrt_le_sqrt hw2).trans_eq (Real.sqrt_sq hB)) (Real.sqrt_nonneg _) hL
    _ = _ := mul_comm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact
end
