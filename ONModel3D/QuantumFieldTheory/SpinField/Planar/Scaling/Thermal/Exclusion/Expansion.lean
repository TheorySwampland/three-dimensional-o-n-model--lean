module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Forest
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-! The one-wall argument of `xy-cft/dose/wall.md` (3). For each order
and each accuracy the prepared magnetic observable may change. Its weighted
second moment is bounded at that accuracy before taking the lattice limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

open Filter MeasureTheory
open NonGaussian (betaChi)
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {T : ℕ → ℝ} {u : ℕ → ℕ} {d y γ : ℝ}

/-- Split the nonnegative wall density equally between the two factors.
This uses only a first moment of the wall itself. -/
private theorem weighted {μ : Measure Ω} {W U : Ω → ℝ} (hn : ∀ ω, 0 ≤ W ω)
    (hw : Integrable W μ) (hu : Integrable (fun ω => W ω * U ω ^ 2) μ) :
    |∫ ω, W ω * U ω ∂μ| ≤
      Real.sqrt (∫ ω, W ω ∂μ) * Real.sqrt (∫ ω, W ω * U ω ^ 2 ∂μ) := by
  have hs (ω : Ω) := Real.sq_sqrt (hn ω)
  have ht (ω : Ω) := Real.mul_self_sqrt (hn ω)
  have h₁ : Integrable (fun ω => Real.sqrt (W ω) ^ 2) μ := by
    simpa only [hs] using hw
  have h₂ : Integrable (fun ω => (Real.sqrt (W ω) * U ω) ^ 2) μ := by
    simpa only [mul_pow, hs] using hu
  simpa only [mul_pow, hs, ← mul_assoc, ht] using
    OrderedPhase.Wick.abs_integral_mul_le_sqrt h₁ h₂

/-- Critical measure used to evaluate each coefficient of the wall
insertion. It does not change when the ring dose is changed. -/
def Test.vacuum (p : Test Ω ι T u d) (i : ι) : Measure Ω :=
  (p.belt.law (u (p.j i)) betaChi).toMeasure

def Test.density (p : Test Ω ι T u d) (e : Bool) (i : ι) (ω : Ω) : ℝ :=
  (p.trial i).wall e (p.belt.spin ω)

/-- Quantitative inputs for one fixed, real thermal table. The first
limit is at criticality. The prepared observable includes the surviving
magnetic windows and the bounded conditional means of any other slots. -/
structure Expansion (p : Test Ω ι T u d) (q : ℝ) (e : Bool) where
  coeff : ι → ℕ → ℝ
  critical : Tendsto (fun i => ∫ ω, p.density e i ω ∂p.vacuum i) p.l (𝓝 0)
  forest : Forest p.l coeff (reading p.belt p.trial T (u ∘ p.j) q e)
  prepare : ∀ k, ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ᶠ i in p.l, ∃ U : Ω → ℝ,
    Integrable (p.density e i) (p.vacuum i) ∧
    Integrable (fun ω => p.density e i ω * U ω ^ 2) (p.vacuum i) ∧
    (∫ ω, p.density e i ω * U ω ^ 2 ∂p.vacuum i) ≤ C ∧
    |coeff i k - ∫ ω, p.density e i ω * U ω ∂p.vacuum i| ≤ ε

variable {p : Test Ω ι T u d} {q : ℝ} {e : Bool}

/-- At fixed order take the critical wall limit with the preparation
accuracy held fixed. The second-moment cost need not stay bounded as
the accuracy improves. -/
theorem Expansion.coeff_zero (a : Expansion p q e) (k : ℕ) :
    Tendsto (fun i => a.coeff i k) p.l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨C, h⟩ := a.prepare k _ (half_pos hε)
  have ht : Tendsto (fun i => Real.sqrt (∫ ω, p.density e i ω ∂p.vacuum i) *
      Real.sqrt C) p.l (𝓝 0) := by
    simpa only [Real.sqrt_zero, zero_mul] using a.critical.sqrt.mul_const (Real.sqrt C)
  filter_upwards [h, ht.eventually_lt_const (half_pos hε)] with i hi hi'
  obtain ⟨U, hw, hu, hC, hε'⟩ := hi
  have hs := weighted (fun ω => (p.trial i).nonneg e (p.belt.spin ω)) hw hu
  have hl := hs.trans_lt ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hC)
    (Real.sqrt_nonneg _)).trans_lt hi')
  rw [Real.dist_eq]
  refine (abs_sub_le _ (∫ ω, p.density e i ω * U ω ∂p.vacuum i) _).trans_lt ?_
  rw [sub_zero]
  exact (add_lt_add_of_le_of_lt hε' hl).trans_eq (add_halves ε)

/-- The fixed-dose wall limit follows by summing the compensated series. -/
theorem Expansion.vanish (a : Expansion p q e) :
    Tendsto (reading p.belt p.trial T (u ∘ p.j) q e) p.l (𝓝 0) :=
  a.forest.vanish a.coeff_zero

theorem Test.vanishes_of_expansion (p : Test Ω ι T u d)
    (h : ∀ q > 0, ∃ e, Nonempty (Expansion p q e)) : p.Vanishes := by
  intro q hq
  obtain ⟨e, ⟨a⟩⟩ := h q hq
  exact ⟨e, a.vanish⟩

/-- The energy bound with the lattice series inputs in place of a
vanishing expectation at the heated temperature. -/
theorem energy_of_expansion (hT : Tendsto T atTop atTop) (hu : Tendsto u atTop atTop)
    (hr : Ratio T u y) (hp : Positive betaChi T m) (hγ : 1 / 2 < γ)
    (hlow : d < 6 * γ → ∃ p : Test Ω ι T u d,
      ∀ q > 0, ∃ e, Nonempty (Expansion p q e)) :
    6 * γ ≤ d ∧ 3 < d := by
  refine energy (Ω := Ω) (ι := ι) hT hu hr hp hγ fun hd => ?_
  obtain ⟨p, h⟩ := hlow hd
  exact ⟨p, p.vanishes_of_expansion h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion
