module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Screens
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Boxes

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Supports

/-! Each physical estimate needs only the recorded early exterior. The
original expanded table and the same prices suffice for every stage. -/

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

def Trimmed (u : ι → Sample A m) (y : ∀ j, Profile ν r κ η (u j).depth) (l : Filter ι)
    (hν : IsFreeBoundaryState betaChi ν) (t : Balance.Track A r J b G)
    (D : ι → ℕ → Site → Word A m → Law A) (s : List (Stage (Word A m × U)))
    (L₀ : ℕ) (d E : ℝ) : Prop :=
  ∀ (i : ℕ) (z : Site) (w n : ℕ), 9*w ≤ 8*n → 4 ≤ n → L₀ ≤ n →
    ∃ N : ℕ, ∃ bound : ℕ → ℕ, ∀ᶠ j in l,
      Ready (u j) (y j) i N →
      bound (u j).layout.leaf.card ≤ (u j).depth →
      let a := (u j).restart r.kernel (D j)
      ∀ (Q : Ports (a.layout.State A U)) (τ : Target a.layout b s (a.depth+1+i) (Trace.window n z) Q),
      τ.Outer →
        Deep (a.volume t (u j).prices hν).experiment.mass Q z w n (costAt d E n)

open Joining.Shield.Layer (Mask)
open History (Disclosure atIndex)

theorem Trimmed.test (h : Trimmed u y l hν t D s L₀ d E) (h₀ : Boxes u y l)
    (i : ℕ) (z : Site) (w n : ℕ) (hw : 9*w ≤ 8*n) (hn : 4 ≤ n) (hl : L₀ ≤ n)
    (Q : ∀ j, Ports ((u j).layout.State A U))
    (hq : ∀ j N, ∀ a : (u j).layout.Area i N, ∃ v : Mask s.length, Located a b s v (Q j))
    (he : ∀ j, Early (u j).layout i (Q j)) :
    ∀ᶠ j in l, Deep ((Sample.family r.kernel u hν D).trial t j).mass (Q j) z w n (costAt d E n) := by
  obtain ⟨N,hN⟩ := (StatisticalMechanics.eventually_subset_box (Trace.window n z)).exists
  obtain ⟨M,B,hB⟩ := h i z w n hw hn hl
  filter_upwards [hB,h₀.ready i M,h₀.deep B,h₀.ready i N] with j hj ha hb hf
  let a := (u j).restart r.kernel (D j)
  obtain ⟨v,hv⟩ := hq j N hf.area
  have h₁ : Deep (a.volume t (u j).prices hν).experiment.mass
      (pullback (Q j) (a.embedding.project b)) z w n (costAt d E n) :=
    hj ha hb (pullback (Q j) (a.embedding.project b))
      (hv.target a.embedding a.separate hN) (hv.outer a.embedding a.separate hN (he j))
  intro X Y Z _ f g p ht
  exact Restart.deep (B := A) (U := U) (m := m) (ρ := r)
    (J := J) (b := b) (G := G) (L := (u j).layout) (r := (u j).raw r.kernel (D j))
    (ν := ν) (Q := Q j) (z := z) (w := w) (n := n) (E := costAt d E n)
    a t (u j).prices hν h₁ f g p ht

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
