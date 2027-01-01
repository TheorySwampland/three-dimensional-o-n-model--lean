module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Gauge.Statement
import Mathlib.Tactic.Positivity

/-! Compare the full central insertion on two representatives.
The energy change disappears in the limit and the central change
transports the translation primitives to the output law. -/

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

theorem diagonal (h : Stable ν η) (hp : Potential.Screen ν η)
    (hg : Potential.Gauge ν η) (m d k : ℕ) (hk : 2 ≤ k) :
    ∃ I ≥ (2:ℕ), ∀ δ > (0:ℝ), ∀ b > (0:ℝ), ∃ e > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x) (_hz : ∀ S x, 0 < entries z S x)
      (hh : Homogeneous z) {V H : Layers A} (hs : Step ν hc q z η),
      Decays q I δ 1 V → Decays q I δ 1 H → ∀ U > (0:ℝ),
      Shifts hs.homogeneous I b U (summed q V - summed q H) →
      Shifts hh k e (C*U) (summed z (Potential.increment hc hq d V V) -
        summed z (Potential.increment hc hq d H H)) := by
  obtain ⟨I,hI,hI'⟩ := hg m d k hk
  let J := I + input d 2
  refine ⟨J,by unfold J; omega,?_⟩
  intro δ hδ b hb
  obtain ⟨e,he,C,hC,ht⟩ := hI' δ hδ 2 (by norm_num) b hb
  obtain ⟨c,hc',B,_,hv⟩ := Potential.tail hp m d 2 (by decide) hδ zero_lt_one
  refine ⟨e,he,C,hC,?_⟩
  intro A _ _ _ _ q z K hc hq hz hh V H hs hV hH U hU hZ
  have h₁ := hV.mono (Nat.le_add_left (input d 2) I) le_rfl le_rfl
  have h₂ := hH.mono (Nat.le_add_left (input d 2) I) le_rfl le_rfl
  have h₃ := hZ.mono (Nat.le_add_left (input d 2) I) le_rfl le_rfl
  rw [mixed h hp hs hq hz hδ zero_lt_one h₁ h₂ h₁ hb h₃]
  rw [← summed_difference hc' (hv hc hq hz hs h₂ h₁) (hv hc hq hz hs h₂ h₂),
    ← mixed_sub]
  refine ht hc hq hz hh hs (hH.mono (Nat.le_add_right ..) le_rfl (by norm_num))
    ((decays_sub (by omega : 1 ≤ J) hV hH).mono (Nat.le_add_right ..) le_rfl
      (by norm_num)) U hU ?_
  rw [summed_difference hδ (hV.mono (by omega) le_rfl le_rfl) (hH.mono (by omega) le_rfl le_rfl)]
  exact hZ.mono (Nat.le_add_right ..) le_rfl le_rfl

theorem linear (h : Stable ν η) (hp : Potential.Screen ν η)
    (hg : Potential.Gauge ν η) (m k : ℕ) (hk : 2 ≤ k) :
    ∃ I ≥ (2:ℕ), ∀ δ > (0:ℝ), ∀ b > (0:ℝ), ∃ e > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x) (_hz : ∀ S x, 0 < entries z S x)
      (hh : Homogeneous z) {V H : Layers A} (hs : Step ν hc q z η),
      Decays q I δ 1 V → Decays q I δ 1 H → ∀ U > (0:ℝ),
      Shifts hs.homogeneous I b U (summed q V - summed q H) →
      Shifts hh k e (C*U) (advance hs.homogeneous hq hs.push (summed q V - summed q H)) := by
  obtain ⟨I,hI,hI'⟩ := diagonal h hp hg m 0 k hk
  refine ⟨I + input 0 2,by omega,?_⟩
  intro δ hδ b hb
  obtain ⟨e,he,C,hC,ht⟩ := hI' δ hδ b hb
  obtain ⟨c,hc',B,_,hv⟩ := Potential.tail hp m 0 2 (by decide) hδ zero_lt_one
  refine ⟨e,he,C,hC,?_⟩
  intro A _ _ _ _ q z K hc hq hz hh V H hs hV hH U hU hZ
  have h₁ := ht hc hq hz hh hs (hV.mono (Nat.le_add_right ..) le_rfl le_rfl)
    (hH.mono (Nat.le_add_right ..) le_rfl le_rfl) U hU (hZ.mono (Nat.le_add_right ..) le_rfl le_rfl)
  have hu {W : Layers A} (hW : Decays q (I + input 0 2) δ 1 W) :
      summed z (Potential.increment hc hq 0 W W) =
        advance hs.homogeneous hq hs.push (summed q W) := by
    have hw := hW.mono (Nat.le_add_left (input 0 2) I) le_rfl le_rfl
    exact leading hc hq hz hs.homogeneous hs.push hδ
      (hW.mono (by omega) le_rfl le_rfl) hc' (hv hc hq hz hs hw hw)
  rwa [hu hV,hu hH,← map_sub] at h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
