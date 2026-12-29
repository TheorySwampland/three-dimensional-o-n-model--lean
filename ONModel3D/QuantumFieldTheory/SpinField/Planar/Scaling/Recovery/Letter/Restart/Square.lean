module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Approximation
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import Mathlib.Tactic.Ring

/-! Weak convergence of the terminal magnetic law handles the
bounded limiting readout. Cauchy-Schwarz controls the cross term
between this readout and the vanishing lattice error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Approx

open MeasureTheory Filter Critical NonGaussian Scaling Layer.Match
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {l : Filter ℕ} {D : ℕ → ℕ}
    {F : ℕ → Ω → ℝ} {X : Field 2 → ℝ} {μ : FieldLaw 2}

theorem sample_square (h : Approx ν S l D F X) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : Tendsto
      (fun k => law ν S (Pack.boxUnit hν) (Bump.mesh (D k))) l (𝓝 μ)) :
    Tendsto (fun k => ∫ σ, X (Sphere.sample ν S (D k) σ)^2 ∂ν.toMeasure) l
      (𝓝 (∫ ω, X ω ^ 2 ∂μ.toMeasure)) := by
  obtain ⟨B,hB⟩ := h.bounded
  let Y : BoundedContinuousFunction (Field 2) ℝ := BoundedContinuousFunction.mkOfBound ⟨X,h.continuous⟩ (B+B)
    (fun u v => by rw [Real.dist_eq]; exact (abs_sub _ _).trans (add_le_add (hB u) (hB v)))
  have he (k) := sample_integral hν hS (D k) (g := fun ω => (X ω)^2) (h.continuous.pow 2).measurable
  simp_rw [he,sq]
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl (Y * Y)

theorem square (h : Approx ν S l D F X) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : Tendsto
      (fun k => law ν S (Pack.boxUnit hν) (Bump.mesh (D k))) l (𝓝 μ)) :
    Tendsto (fun k => ∫ σ, (F k σ)^2 ∂ν.toMeasure) l
      (𝓝 (∫ ω, X ω ^ 2 ∂μ.toMeasure)) := by
  let Y (k) (σ) := X (Sphere.sample ν S (D k) σ)
  let E (k) (σ) := F k σ - Y k σ
  have hi (k) : Integrable (fun σ => (Y k σ)^2) ν.toMeasure :=
    ((h.realized k).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj (k) : Integrable (fun σ => E k σ * Y k σ) ν.toMeasure :=
    (((h.source k).sub (h.realized k)).mul (h.realized k)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hy := h.sample_square hν hS hl
  have hc : Tendsto (fun k => ∫ σ, E k σ * Y k σ ∂ν.toMeasure) l (𝓝 0) := by
    have hb := h.error.sqrt.mul hy.sqrt
    rw [Real.sqrt_zero,zero_mul] at hb
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hb)
    rw [Real.norm_eq_abs]
    exact OrderedPhase.Wick.abs_integral_mul_le_sqrt (h.integrable_error k) (hi k)
  have ht := (h.error.add (hc.const_mul 2)).add hy
  rw [mul_zero,add_zero,zero_add] at ht
  refine ht.congr fun k => ?_
  rw [← integral_const_mul,← integral_add (h.integrable_error k) ((hj k).const_mul _),
    ← integral_add (f := fun σ => (E k σ)^2 + 2 * (E k σ * Y k σ))
      ((h.integrable_error k).add ((hj k).const_mul 2)) (hi k)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [E,Y]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Approx
