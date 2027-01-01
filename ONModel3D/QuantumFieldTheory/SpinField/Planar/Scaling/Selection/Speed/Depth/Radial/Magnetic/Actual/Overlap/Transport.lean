module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Source
import Mathlib.Tactic.Positivity

/-! Combine the linear field and all nonlinear terms before
replacing the representative at the output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Finset MeasureTheory Reference UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Real (exp)
open Actual.Update (Layers)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Precision} {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {hh : Homogeneous q} {m s n a N k d : ℕ} {δ D b M : ℝ}
    {H V : Layers A}
open Actual.Update
open Actual.Update.Ring
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Reading.Orbit.Insertion (Degree)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

open Selection.Speed.Depth.Radial.Magnetic.Word.Fold
open Filter NonGaussian
local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {η ρ c C : ℝ}
variable [Nonempty A] {z : Letters A} {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {hz : ∀ S x, 0 < entries z S x}
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Transport (summed_hasSum)
open Chain.Scale.Report.Gain.Carrier.Tier (decays_sub zeroMean_sum)
open scoped Topology

theorem transport (h : Stable ν η) (hp : Potential.Screen ν η)
    (hg : Potential.Gauge ν η) (m d k : ℕ) (hk : 1 ≤ k) :
    ∃ I ≥ (2:ℕ), ∀ δ > (0:ℝ), ∀ b > (0:ℝ), ∃ e > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x) (_hz : ∀ S x, 0 < entries z S x)
      (hh : Homogeneous z) {V H : Layers A} (hs : Step ν hc q z η),
      Decays q I δ 1 V → Decays q I δ 1 H → ∀ U > (0:ℝ),
      Shifts hs.homogeneous I b U (summed q V - summed q H) →
      Shifts hh (2*k) e (C*U) (advance hs.homogeneous hq hs.push (summed q V - summed q H) +
        (summed z (stage hc hq z d V) - summed z (stage hc hq z d H))) := by
  obtain ⟨I,hI,hI'⟩ := linear h hp hg m (2*k) (by omega)
  obtain ⟨J,_,hJ'⟩ := stages h hp hg m d k hk
  refine ⟨I+J,by omega,?_⟩
  intro δ hδ b hb
  obtain ⟨e,he,C,hC,ht⟩ := hI' δ hδ b hb
  obtain ⟨f,hf,D,hD,hu⟩ := hJ' δ hδ b hb
  refine ⟨min e f,lt_min he hf,C+D,by positivity,?_⟩
  intro A _ _ _ _ q z K hc hq hz hh V H hs hV hH U hU hZ
  have h₁ := ht hc hq hz hh hs (hV.mono (Nat.le_add_right ..) le_rfl le_rfl)
    (hH.mono (Nat.le_add_right ..) le_rfl le_rfl) U hU (hZ.mono (Nat.le_add_right ..) le_rfl le_rfl)
  have h₂ := hu hc hq hz hh hs (hV.mono (Nat.le_add_left ..) le_rfl le_rfl)
    (hH.mono (Nat.le_add_left ..) le_rfl le_rfl) U hU (hZ.mono (Nat.le_add_left ..) le_rfl le_rfl)
  rw [add_mul]
  exact Shifts.add (lt_min he hf) hk (h₁.mono le_rfl (min_le_left ..) le_rfl)
    (h₂.shift.mono le_rfl (min_le_right ..) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
