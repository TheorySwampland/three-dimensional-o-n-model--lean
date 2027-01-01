module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Trimmed

/-! Discharge every observation using only the early exterior support.
Arbitrarily long interval tests stop at their upper endpoint. -/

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

open History (Disclosure atIndex)

theorem Trimmed.screens (h : Trimmed u y l hν t D s L₀ d E) (h₀ : Boxes u y l)
    (hs : Disclosure (b ∘ Prod.snd) s) :
    Screens (Sample.family r.kernel u hν D) l t s L₀ d E := by
  let f := Sample.family r.kernel u hν D
  change Screens f l t s L₀ d E
  constructor
  · intro a ha S z n hn hl
    obtain ⟨u,rfl⟩ := stage_index ha
    exact h.test h₀ 0 z 0 n (by omega) hn hl _ (fun j _ hv =>
      ⟨_,(f.rows j).located_first t (f.prices j) f.free hv hs u S⟩) (fun j =>
        (f.rows j).early_first t (f.prices j) f.free (atIndex s u) S)
  · intro w n hw hn hl
    exact h.test h₀ 0 0 w n (by omega) hn hl _ (fun j _ hv =>
      ⟨_,(f.rows j).located_start t (f.prices j) f.free hv s⟩) (fun j =>
        (f.rows j).early_start t (f.prices j) f.free)
  · intro i w n hw hn hl
    exact h.test h₀ (i+1) 0 w n hw hn hl _ (fun j _ hv =>
      ⟨_,(f.rows j).located_last t (f.prices j) f.free hv s⟩) (fun j =>
        (f.rows j).early_last t (f.prices j) f.free i)
  · intro i a ha S z w n hw hn hl
    obtain ⟨u,rfl⟩ := stage_index ha
    exact h.test h₀ (i+1) z w n (by omega) hn hl _ (fun j _ hv =>
      ⟨_,(f.rows j).located_fine t (f.prices j) f.free hv hs u S⟩) (fun j =>
        (f.rows j).early_fine t (f.prices j) f.free i (atIndex s u) S)
  intro i k w n hw hn hl
  exact h.test h₀ (i+k+1) 0 w n (by omega) hn hl _ (fun j _ hv =>
    ⟨_,(f.rows j).located_interval t (f.prices j) f.free hv s⟩) (fun j =>
      (f.rows j).early_interval t (f.prices j) f.free i k)

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
