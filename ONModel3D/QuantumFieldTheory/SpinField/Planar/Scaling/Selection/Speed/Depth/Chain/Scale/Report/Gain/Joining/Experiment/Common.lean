module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Canonical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Costs

/-! Select the canonical record, tolerances, rates and grade thresholds before
restricting to any visiting filter in the real family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open StatisticalMechanics NonGaussian
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open LayerBridge.Exterior (read)
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] {m i k N : ℕ} {ι : Type}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {l : Filter ι}
    {H : Word A m → Law A} {β : Group3 →* Equiv.Perm A}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : Tier.Route A (Word A m)} {κ η : ℝ} {u : ι → Sample A m}
    {D : ι → ℕ → Site → Word A m → Law A}

open History (Stage)
open Joining.Projection (costAt)
open Joining.Shield.Layer (Target)
variable {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {J : Word A m → Law U} {b : U → A} {G : Balance.Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Balance.Track A r J b G}
    {L₀ : ℕ} {d E : ℝ} {hν : IsFreeBoundaryState betaChi ν}
    {y : ∀ j, Profile ν r κ η (u j).depth}

open Spectrum (Base)
open History (Disclosure)
open Meet.Terminal (rule)
variable {a : Rates} {Q : Letters A} {K : Channel (width m) A}
    {x : Base β K Q} {z : Calibration.Series β x.interior N a.H}

variable {M N₀ start L' L : ℕ} {C R F W B γ : ℝ}

theorem common (β : Group3 →* Equiv.Perm A) (t : Balance.Track A r J b G)
    {hc : Meet.Mixing.Interior K} (hr : r.kernel = rule hc 0)
    (hν : IsFreeBoundaryState betaChi ν) (hs : Steady ν m L) (hL : 1 ≤ L)
    (hκ : 0 < κ) (hu : κ ≤ 1) :
    ∃ s : List (Stage (Word A m × U)), History.Matches s J G ∧
      Disclosure (b ∘ Prod.snd) s ∧ Passage.Cover.Canonical A r J s ∧
      ∀ (W : ℝ) {start : ℕ}, 8 ≤ start → ∀ (j' : ℕ) {B γ : ℝ} (_ : 0 ≤ B) (_ : 0 < γ)
        {M N₀ : ℕ} (_ : 1025 ≤ M) (_ : 4 ≤ N₀) {d E : ℝ} (_ : 0 < d) (_ : 0 < E)
        (fee : ℝ) (L' : ℕ) {R C F : ℝ} (_ : 0 < R) (_ : 0 ≤ C) (_ : 0 ≤ F),
      ∃ (a : Rates) (δ : ℝ), Profile.Uniform ν m L κ W start j' B γ a.seed ∧
        Capacity hc fee δ a.H ∧ a.M = M ∧ a.depth = N₀ ∧ a.d = d ∧ a.E = E ∧
        a.L = L' ∧ a.η ≤ R ∧ a.C = C ∧ a.F = F+1 ∧
        ∀ (j₀ j : ℕ), ∃ o : Passage.Parameters, o.j₀ = j₀ ∧ o.j = j ∧
          ∀ {I : Type} {l : Filter I} {q : I → Letters A},
            (∀ᶠ i in l, Admits a ν β K t s (q i)) →
              ∀ᶠ i in l, o.Realizes ν β K t s (q i) := by
  obtain ⟨s,hm,hd,hc',h⟩ := canonical ν β t hr
  refine ⟨s,hm,hd,hc',?_⟩
  intro W start ha j' B γ hB hγ M N₀ hM hN d E hd hE fee L' R C F hR hC hF
  obtain ⟨a,δ,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ :=
    Rates.choose hc hν hs hL hκ hu W ha j' hB hγ hM hN hd hE fee L' hR hC hF
  refine ⟨a,δ,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,?_⟩
  intro j₀ j
  obtain ⟨o,ho,hj,hp⟩ := h a j₀ j
  exact ⟨o,ho,hj,fun {_ _ q} hv => hv.mono (fun i hi => hp (q i) hi)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
