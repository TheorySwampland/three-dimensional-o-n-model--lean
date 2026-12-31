module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Screens
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Boxes

/-! Take the number of priced cells into account only after fixing the
test geometry. The eventual depth condition pays the resulting threshold. -/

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

namespace Profile

def Targets (u : ι → Sample A m) (y : ∀ j, Profile ν r κ η (u j).depth) (l : Filter ι)
    (hν : IsFreeBoundaryState betaChi ν) (t : Balance.Track A r J b G)
    (D : ι → ℕ → Site → Word A m → Law A) (s : List (Stage (Word A m × U)))
    (L₀ : ℕ) (d E : ℝ) : Prop :=
  ∀ (i : ℕ) (z : Site) (w n : ℕ), 9*w ≤ 8*n → 4 ≤ n → L₀ ≤ n →
    ∃ N : ℕ, ∃ bound : ℕ → ℕ, ∀ᶠ j in l,
      Ready (u j) (y j) i N →
      bound (u j).layout.leaf.card ≤ (u j).depth →
      let a := (u j).restart r.kernel (D j)
      ∀ Q : Ports (a.layout.State A U), Target a.layout b s (a.depth+1+i) (Trace.window n z) Q →
        Deep (a.volume t (u j).prices hν).experiment.mass Q z w n (costAt d E n)

theorem Targets.shields (h : Targets u y l hν t D s L₀ d E) (h₀ : Boxes u y l) :
    (Sample.family r.kernel u hν D).Shields l t s L₀ d E := by
  intro i z w n hw hn hl
  obtain ⟨N,B,hB⟩ := h i z w n hw hn hl
  filter_upwards [hB,h₀.ready i N,h₀.deep B] with j hj ha hb
  exact ⟨(u j).restart r.kernel (D j),hj ha hb⟩

theorem Targets.screens (h : Targets u y l hν t D s L₀ d E) (h₀ : Boxes u y l)
    (hs : History.Disclosure (b ∘ Prod.snd) s) :
    Screens (Sample.family r.kernel u hν D) l t s L₀ d E :=
  (h.shields h₀).screens (h₀.expands hν D) hs

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
