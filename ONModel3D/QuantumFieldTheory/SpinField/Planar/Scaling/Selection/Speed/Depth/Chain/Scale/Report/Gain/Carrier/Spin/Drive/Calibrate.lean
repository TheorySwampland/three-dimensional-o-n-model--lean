module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A potential on the original record and its cubic average
are calibrated on exactly the same late layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive

open NonGaussian Filter Finset MeasureTheory Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (grouped combine)
open Recovery.Letter.Restart.Symmetry (Group3)
open Selection.Meet.Reading (positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Tier (Route Symmetric Respects average)
open Balance (Schedule Screened Charged Update)

local notation "Ω" => SpinConfiguration 2

theorem calibrated {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {L : ℕ → ℕ} {κ ε : ℝ} {β : Group3 →* Equiv.Perm A}
    {q : ℕ → Letters A} {P : ∀ i, Recovery.Letter.Sensor A 0 (L i)}
    {g : ℕ → ∀ n, Word A n → ℝ} (hh : ∀ i, Homogeneous (q i)),
    0 < κ → ε ≤ η → (∀ᶠ i in atTop, Reported ν (q i) (P i) κ ε) →
    (∀ k : ℕ, 0 < k → ∃ d > (0:ℝ), ∃ D > (0:ℝ), ∀ᶠ i in atTop,
      Potential (hh i) (g i) ∧ Decays (q i) (2*k) d D (g i)) →
    (∀ k : ℕ, 0 < k → ∃ d > (0:ℝ), ∃ D > (0:ℝ), ∀ᶠ i in atTop,
      Symmetric β (q i) ∧ Potential (hh i) (average β (g i)) ∧
        Decays (q i) (2*k) d D (average β (g i))) →
    Bounded β κ q g := by
  obtain ⟨η,hη,h⟩ := Relative.calibrated_of_seen hν
  refine ⟨η,hη,?_⟩
  intro A _ _ _ _ L κ ε β q P g hh hκ hε hrep hraw havg k hk
  obtain ⟨d₀,hd₀,D₀,hD₀,hraw⟩ := hraw k hk
  obtain ⟨d₁,hd₁,D₁,hD₁,havg⟩ := havg k hk
  obtain ⟨d,hd,D,hD,hs⟩ := h κ hκ k hk (min d₀ d₁) (lt_min hd₀ hd₁)
    (max D₀ D₁) (hD₀.trans_le (le_max_left _ _))
  refine ⟨d,hd,D,hD,?_⟩
  filter_upwards [hrep,hraw,havg] with i hi hf hg
  have hl : Lower (q i) κ := by
    rw [← hi.draw]
    exact Reference.Sensor.lower _ ν hκ.le (fun σ j a => hi.floor σ j a)
  have ht : Relative.Seen ν η (q i) :=
    ⟨_,P i,hi.mass,fun n hn j hj => (hi.small n hn j hj).trans hε⟩
  exact ⟨⟨hh i,hl,hg.1,hs hl (hh i) ht hf.1 (hf.2.mono le_rfl (min_le_left _ _)
    (le_max_left _ _))⟩,hs hl (hh i) ht hg.2.1 (hg.2.2.mono le_rfl
      (min_le_right _ _) (le_max_right _ _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive
