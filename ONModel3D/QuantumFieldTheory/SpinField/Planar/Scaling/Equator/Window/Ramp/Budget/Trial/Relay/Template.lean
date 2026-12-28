module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Harmonic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A per-exterior square-root comparison from the two-frequency
determinant, the even template cost and the high-mode bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics PhaseDiagram

variable {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)} {C D : Finset Site}

/-- Zero mode relative to its aligned value, with the inner table wired. -/
def fraction (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C : Finset Site)
    (σ : SpinConfiguration 2) : ℝ :=
  ground β μ D C σ (aligned C) / peak β μ D C

theorem continuous_fraction (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (D C : Finset Site) : Continuous (fraction β μ D C) :=
  ((joint_ground β μ D C).comp (continuous_id.prodMk continuous_const)).div_const _

/-- The difference-vector square in the two-frequency Gram estimate,
divided by the two true template marginals. -/
def defect (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C : Finset Site)
    (σ : SpinConfiguration 2) (y : Pattern 2 C) : ℝ :=
  ground β μ D C σ y + ground β μ D C (rotateConfig XY.spinConjugation σ) y -
    2 * ground β μ D C XY.aligned y * fraction β μ D C σ

theorem continuous_defect (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (D C : Finset Site) (σ : SpinConfiguration 2) : Continuous (defect β μ D C σ) := by
  have hc := joint_ground β μ D C
  exact ((continuous_curry σ hc).add (continuous_curry _ hc)).sub
    ((continuous_const.mul (continuous_curry _ hc)).mul continuous_const)

theorem defect_mean (hμ : ResamplesWindow β C μ) (hC : C ⊆ D) (σ : SpinConfiguration 2) :
    (∫ y, defect β μ D C σ y ∂base μ C) = 2 * (1 - fraction β μ D C σ) := by
  have hi (τ) : Integrable (ground β μ D C τ) (base μ C) :=
    (continuous_curry τ (joint_ground β μ D C)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  let τ := rotateConfig XY.spinConjugation σ
  have hj : Integrable (fun y => ground β μ D C σ y + ground β μ D C τ y)
      (base μ C) := (hi σ).add (hi τ)
  unfold defect
  rw [integral_sub hj (((hi XY.aligned).const_mul _).mul_const _),
    integral_add (hi σ) (hi τ), integral_mul_const, integral_const_mul]
  simp only [ground_mass hμ hC]
  ring

/-- Fixed-exterior estimates before taking square roots. All functions
are the Fourier integrals of the original window law. -/
structure Modes (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (D C : Finset Site) (σ : SpinConfiguration 2) : Prop where
  positive : 0 < harmonic β μ D C 1
  small : 2 * harmonic β μ D C 1 + 4 * harmonic β μ D C 2 ≤ 1 / 2
  first : ∀ y, |mode β μ D C 1 σ y| ≤ ground β μ D C σ y * harmonic β μ D C 1
  tail : ∀ y, |channel β μ D C σ y - ground β μ D C σ y - 2 * mode β μ D C 1 σ y| ≤
    4 * ground β μ D C σ y * harmonic β μ D C 2
  determinant : ∀ y, (harmonic β μ D C 1 * (2 * mode β μ D C 1 σ y -
    (model β μ D C (signal β μ D C σ) y - 1))) ^ 2 ≤
      4 * ground β μ D C σ y * harmonic β μ D C 2 * defect β μ D C σ y

/-- For one fixed exterior, the determinant pays only the discrepancy
of the outer zero mode. No average over the exterior has yet been taken. -/
theorem Modes.fixed {σ : SpinConfiguration 2} (h : Modes β μ D C σ)
    (hμ : ResamplesWindow β C μ) (hC : C ⊆ D)
    (hw : ∀ y i, |wire β μ D C y i| ≤ 1 / 4) (hs : ∀ i, |signal β μ D C σ i| ≤ 1) :
    error β μ D C (signal β μ D C) σ ≤
      12 * loss (base μ C) (ground β μ D C σ) (fun _ => 1) +
      48 * (harmonic β μ D C 2 / harmonic β μ D C 1 ^ 2) * (1 - fraction β μ D C σ) +
      96 * harmonic β μ D C 2 ^ 2 := by
  let ρ := ground β μ D C σ
  let d := defect β μ D C σ
  let A := 24 * (harmonic β μ D C 2 / harmonic β μ D C 1 ^ 2)
  let B := 96 * harmonic β μ D C 2 ^ 2
  let u := fun y => (Real.sqrt (ρ y) - 1) ^ 2
  have hc : Continuous ρ := continuous_curry _ (joint_ground _ _ _ _)
  have hi : Integrable u (base μ C) :=
    ((hc.sqrt.sub continuous_const).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable d (base μ C) :=
    (continuous_defect _ _ _ _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hk : Integrable ρ (base μ C) := hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hl : error β μ D C (signal β μ D C) σ ≤
      ∫ y, 12 * u y + A * d y + B * ρ y ∂base μ C := by
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (((hi.const_mul _).add (hj.const_mul _)).add (hk.const_mul _))
    refine ae_of_all _ fun y => ?_
    exact scalar_loss (ground_pos _ _ _ _ _ _)
      (by linarith only [(abs_le.mp (model_bound hw hs y)).1])
      h.positive h.small (h.first y) (h.tail y) (h.determinant y)
  have hu : Integrable (fun y => 12 * u y + A * d y) (base μ C) :=
    (hi.const_mul _).add (hj.const_mul _)
  refine hl.trans_eq ?_
  rw [integral_add hu (hk.const_mul _), integral_add (hi.const_mul _) (hj.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  simp only [A, B, d, u, ρ, defect_mean hμ hC, ground_mass hμ hC, loss, Real.sqrt_one]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
