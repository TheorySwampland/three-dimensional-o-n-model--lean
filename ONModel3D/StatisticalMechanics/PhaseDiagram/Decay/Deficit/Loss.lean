module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Sequence
import NonGaussianQFT.GaussianMoment

/-! A fixed loss at the fast records: along records with vanishing loss the
window has a Gaussian limit, non-gaussianity/summable/strict.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Filter MeasureTheory ProbabilityTheory
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.Critical
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint fourth_moment_eq_of_gaussianLaw)
open Flat (loss mesh mesh_val meshRadius_mesh boundary_input drift flat_limit exists_limit)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem latticeField_window (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (φ : RealTest) (n : ℕ)
    (σ : SpinConfiguration N) :
    latticeField (varianceUnit ν hg) (mesh n) σ (componentTest i φ) =
      Critical.amplitude ν (2^n) * windowField φ i (2^n) σ := by
  have h := hasSum_component (isLatticeField (varianceUnit ν hg)) (mesh n) σ i φ
  rw [meshRadius_mesh] at h
  rw [← h.tsum_eq, tsum_mul_left, windowField]
  simp only [mesh_val, Nat.cast_pow, Nat.cast_ofNat]

/-- The deficit in the units of the field limit. -/
theorem deficit_field (hg : ∀ x, 0 ≤ spinTwoPoint ν x) {φ : RealTest} {n : ℕ} {c : ℝ}
    (h : c * (∫ σ, windowField φ i (2^n) σ ^ 2 ∂ν.toMeasure)^2 ≤
      (∫ σ, windowField φ i (2^n) σ ^ 2 ∂ν.toMeasure)^2 -
        (∫ σ, windowField φ i (2^n) σ ^ 4 ∂ν.toMeasure) / 3) :
    c * (∫ σ, latticeField (varianceUnit ν hg) (mesh n) σ (componentTest i φ) ^ 2
        ∂ν.toMeasure)^2 ≤
      (∫ σ, latticeField (varianceUnit ν hg) (mesh n) σ (componentTest i φ) ^ 2 ∂ν.toMeasure)^2 -
        (∫ σ, latticeField (varianceUnit ν hg) (mesh n) σ (componentTest i φ) ^ 4
          ∂ν.toMeasure) / 3 := by
  simp only [latticeField_window, mul_pow, integral_const_mul]
  have h4 : 0 ≤ Critical.amplitude ν (2^n) ^ 4 := by positivity
  have := mul_le_mul_of_nonneg_left h h4
  linarith

/-- The loss is bounded below at the fast records. -/
theorem loss_of_deficit (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) {η : ℝ}
    {φ : RealTest} (hφ : IsWindow φ) {C c : ℝ} (hc : 0 < c)
    (hd : ∃ n₀ : ℕ, ∀ n ≥ n₀, IsRecord (double i j ν) (1+η) C (2^n) →
      c * (∫ σ, windowField φ i (2^n) σ ^ 2 ∂ν.toMeasure)^2 ≤
        (∫ σ, windowField φ i (2^n) σ ^ 2 ∂ν.toMeasure)^2 -
          (∫ σ, windowField φ i (2^n) σ ^ 4 ∂ν.toMeasure) / 3) :
    ∃ δ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, IsRecord (double i j ν) (1+η) C (2^n) →
      δ ≤ loss (fun x => (h.point x).1) (n+1) - loss (fun x => (h.point x).1) n := by
  obtain ⟨hi,h₀,hX⟩ := boundary_input hN h
  have hg := hi.positive.twoPoint_nonneg
  obtain ⟨n₁,hd⟩ := hd
  suffices h' : ∃ δ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, loss (fun x => (h.point x).1) (n+1) -
      loss (fun x => (h.point x).1) n < δ → ¬ IsRecord (double i j ν) (1+η) C (2^n) by
    obtain ⟨δ,hδ,n₀,h'⟩ := h'
    exact ⟨δ,hδ,n₀,fun n hn hr => not_lt.mp fun hl => h' n hn hl hr⟩
  refine Flat.of_flat hN h fun m hm hf => ?_
  by_contra! hm'
  obtain ⟨k,μ,S,hk,hl,hs,ho,hnd⟩ := exists_limit hi hm
  have hG := (flat_limit hi h₀ hX (hm.comp hk) (hf.comp hk.tendsto_atTop) hl hs ho hnd).1
    (componentTest i φ)
  have hF := isLatticeField (N := N) (varianceUnit ν hg)
  have hp := hnd.2 i φ hφ.nonzero
  have hx : Measurable (fun ω : QuantumFieldTheory.SpinField.Field N => ω (componentTest i φ)) :=
    (continuous_eval_const _).measurable
  have h4 : (∫ ω, (ω (componentTest i φ)) ^ 4 ∂μ.toMeasure) =
      3 * (∫ ω, (ω (componentTest i φ)) ^ 2 ∂μ.toMeasure) ^ 2 :=
    fourth_moment_eq_of_gaussianLaw ⟨hx.aemeasurable, IsGaussian.eq_gaussianReal _ hG⟩ (hnd.1 _)
  have h2 := hF.power_tendsto hl (componentTest i φ) 2
  have hle := le_of_tendsto_of_tendsto ((h2.pow 2).const_mul c)
    ((h2.pow 2).sub ((hF.power_tendsto hl (componentTest i φ) 4).div_const 3)) (by
      filter_upwards [(hm.comp hk).tendsto_atTop.eventually_ge_atTop n₁] with n hn
      exact deficit_field hg (hd _ hn (hm' (k n))))
  rw [h4] at hle
  have := mul_pos hc (pow_pos hp 2)
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
