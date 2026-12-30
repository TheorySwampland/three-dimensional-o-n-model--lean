module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Barrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Opening.Access
import Mathlib.Tactic.Positivity

/-! One accepted step gives an exact pair of physical readings. Enlarge the logarithmic interval once to prepare every shorter comparison chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Filter Meet MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route coarse duo Masks)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2
open Carrier (Reported)
open Recovery.Layer.Band.Tree (grouped)
open NonGaussian (betaChi)
open Real

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {b m K : ℕ} {r : Route A (Word A b)}
    {η κ : ℝ} {e : A ≃ A} {p q : Letters A} {l : Filter ℕ} {w : ℕ → ℝ}

def Witness (ν : ProbabilityMeasure Ω) (r : Route A (Word A b)) (η κ : ℝ)
    (e : A ≃ A) (p q : Letters A) : Prop :=
  ∃ (L : ℕ) (P : Sensor A 0 L), Reported ν p P κ η ∧ Flips P e ∧
    r.Valid (grouped P b) η ∧ signalLaw ν (coarse (grouped P b) r.kernel) = q

theorem Witness.provides (hν : IsFreeBoundaryState betaChi ν)
    (x : Witness ν r η κ e p q) :
    Homogeneous p ∧ Lower p κ ∧ ReadLimit ν e p ∧ Nonempty (Approximation ν b r η p q) := by
  obtain ⟨L,P,h,he,hv,rfl⟩ := x
  rw [← h.draw]
  exact ⟨stationary hν h.repeated,
    Reference.Sensor.lower _ ν h.positive.le (fun σ i a => h.floor σ i a),
    ReadLimit.of_read (read_sensor he ν),⟨exactPair ν P h.repeated hv⟩⟩

theorem ready_of_witness {p : ℕ → Letters A} (hν : IsFreeBoundaryState betaChi ν)
    (h : ∀ i ≤ K, Witness ν r η κ e (p i) (p (i+1))) : Ready ν b r η κ e K p := by
  have hh := fun i hi => (h i hi).provides hν
  exact ⟨⟨fun i hi => (hh i hi).1,fun i hi => (hh i hi).2.1,fun i hi => (hh i hi.le).2.2.2⟩,
    fun i hi => (hh i hi).2.2.1⟩

theorem window_ready {p : ℕ → ℤ → Letters A} (hν : IsFreeBoundaryState betaChi ν)
    (h : ∀ C > (0:ℝ), ∀ L : ℝ, ∀ᶠ s in sample l w m L,
      ∀ j : ℤ, (j.natAbs:ℝ) ≤ C*(1-log s.2) →
        Witness ν r η κ e (p s.1.1 (s.1.2.val + j)) (p s.1.1 (s.1.2.val + (j+1)))) :
    Opening.Moving ν r η κ e l w m p := by
  intro C hC L
  filter_upwards [h (C+C) (by positivity) L] with s hs j hj K hK
  apply ready_of_witness hν
  intro i hi
  have hu := hs _ (Opening.shift_bound hi hj hK)
  simpa only [Opening.chain, Nat.cast_add, Nat.cast_one, add_assoc] using hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
