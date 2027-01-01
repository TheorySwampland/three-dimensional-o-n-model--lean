module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Input
import Mathlib.Tactic.Positivity

/-! Recover the symmetric field, the one-step data and the
underlying coarsening on each requested interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream

open Filter Finset Reference MeasureTheory
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects average Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Adjacent ValidStep)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Relative (variation)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Update (Layers Invariant)
open Residual (slice after Rep)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A} {r : Route A (Word A m)}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ i, Lower (p i) κ} {hq : ∀ i, Lower (q i) κ}
    {hh : ∀ i, Homogeneous (q i)} {V : Time → Layers A} {N : ℕ} {D : Detector A X}
    {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}

open Chain.Scale.Report.Gain.Carrier.Tier (variation_average variation_decays average_carry)

namespace Data

variable (h : Data ν δ hc β r μ hκ l y hp hq hh V D hN hs)
include h

theorem base (k : ℕ) (hk : 1 ≤ k) (B : ℝ) (hB : 0 < B) :
    ∃ d > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in slice l y B,
      Symmetric β (q s) ∧ Invariant β (V s) ∧ Decays (q s) (2*k) d C (V s) := by
  obtain ⟨d,hd,C,hC,hv⟩ := h.edges k hk B hB
  refine ⟨d,hd,2*C+C,by positivity,?_⟩
  filter_upwards [hv] with s hs'
  obtain ⟨f,_,g,_,hf,hg,he,_⟩ := hs'
  rw [he]
  refine ⟨hg.base.symmetric,?_,variation_decays (Meet.Reading.positive (hp s) hκ)
    (Meet.Reading.positive (hq s) hκ) (by omega) hf.averaged.decays hg.averaged.decays⟩
  rw [variation_average hf.base.symmetric hg.base.symmetric]
  exact average_carry β _

theorem step (hδ : δ ≤ η) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ s in slice l y B, Update.Ring.Step ν hc (q s) (q (after s)) η ∧
      Symmetric β (q s) ∧ Symmetric β (q (after s)) := by
  obtain ⟨_,_,_,_,hv⟩ := h.edges 1 le_rfl B hB
  filter_upwards [h.valid B hB,hv] with s hs' hv
  obtain ⟨L,P,O,hP,hO,he,_⟩ := hs'
  obtain ⟨_,_,_,_,_,hg,_⟩ := hv
  exact ⟨⟨hh s,hg.push,L,P,O,κ,δ,hδ,hP,hO,he⟩,hg.base.symmetric,hg.top.symmetric⟩

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream
end
