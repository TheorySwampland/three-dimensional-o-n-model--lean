module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Sink.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Average
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Selection of a dense inner sector with one common finite sink.
The ordinary history is imposed only at the larger radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Collision.Fusion (A)
open Return (Active)

open Qualification (amplitude)
open ResidencePower (extent)

variable {α ρ B : ℝ}

theorem inner (hα : 0 < α) (hα' : α < 1) (hρ : 3-α < ρ) (hr : ρ < 3) (hB : 0 < B) :
    ∃ L : ℕ, ∃ δ > (0:ℝ), ∃ M : ℕ, ∀ (β : Band) (i j : ℕ), i+M ≤ j →
      Charge.Regular (X β) (1+α) B (2^j) →
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) ((2:ℝ)^ρ) (2^i) →
      ∃ x ∈ box (20*2^j), (2:ℝ)^j ≤ ‖x‖ ∧ x ≤ 0 ∧
        Visit.Selected (XY.freeState β) x (2^i) L δ := by
  have hp : 0 ≤ ρ := by linarith only [hα', hρ]
  obtain ⟨C, hC, hc⟩ := Sink.bounds hα hB hp hr
  obtain ⟨J, hj⟩ := eventually_atTop.mp hc
  obtain ⟨D, δ, hδ, hh⟩ := Sink.readings hp hr hC
  obtain ⟨ε, hε, hs⟩ := Average.select D hδ hC
  have htend := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)
  obtain ⟨T, ht⟩ := (htend.eventually_ge_atTop (2 * extent D)).exists
  refine ⟨2*extent D, ε, hε, max J T, ?_⟩
  intro β i j hij h hi
  have hg : 2 * extent D * 2^i ≤ 2^j := by
    refine (Nat.mul_le_mul_right (2^i) ht).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hu := hj j (by omega) β h i (by omega) hi
  obtain ⟨E, F, hE, hF, hef, he, hf⟩ := Average.windows D (2^i)
  have hν := Active.band β
  simpa only [Nat.cast_pow, Nat.cast_two] using
    hs hν (by positivity) (by positivity) hg hE hF hef
      (hh β i j hg hu hi E F hE hF he hf) (hu.cap hν _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer
end
