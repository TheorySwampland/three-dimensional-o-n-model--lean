module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Boxes
import Mathlib.Tactic.GCongr

/-! A growing Euclidean chart covers every fixed box. The same visits give
the grouped scale and all required restart heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (child grouped)
open Recovery.Separation.Transfer (Vanishes Square)
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {X : Type} [MeasurableSpace X] {ρ : Measure X}
    {A : Type} [Fintype A] {I J : Type} [Fintype I] [Fintype J]


open Critical NonGaussian
open Carrier.Spin.Joint (Accompanies)
open Equator.Rigid (normalizedLaw axialUnit)
open Recovery.Plane (Realization)
open Recovery.Strong.Mesh (field)

variable [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {Q : FieldLaw 2} {p : RealTest} {L m : ℕ}
    {W : Reader A} {hν : IsFreeBoundaryState betaChi ν}
    {P : ∀ i, Sensor A 0 (Chain.radius m L i)}
    {j : ℕ → ℕ} {π : ℕ → X → SpinConfiguration 2} {G : X → Field 2}

open Translation (Tilt)
open Carrier.Spin.Drive (Spans)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {H : Word A m → Law A} {D : Field 2 → Field 2} {a : ℕ → Sample A m}
    {R : Reference.Sensor (Field 2) (Word A m)} {V : Finset Site} {N : ℕ}

variable {u : ℕ × ℕ → Sample A m} {T : ℕ → Tilt (Word A m)}
    {R₀ : ℕ → Reference.Sensor (Field 2) (Word A m)} {s : ℕ → ℕ}
    {l : ℕ → ℕ → ℕ} {c : Spacing}

open Profile (Aligned Local stop)
variable {r : Tier.Route A (Word A m)} {κ η Δ : ℝ} {w : ℕ → Letters A}
    {y : ∀ j, Profile ν r κ η (u j).depth}
    {o v k t : ℕ → ℕ → ℕ}

namespace Reading


private theorem reach_mono (m k : ℕ) : Monotone (reach m k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih =>
    intro i j h
    exact ih (show Recovery.Layer.Band.Tree.combine i m ≤ Recovery.Layer.Band.Tree.combine j m by
      unfold Recovery.Layer.Band.Tree.combine
      gcongr)

variable (hv : Visits ν S p Q L u y w P o v k t s)

include hv in
theorem Visits.on_axis : Profile.OnAxis u y (atTop.curry atTop) L := by
  change ∀ᶠ n in atTop, ∀ᶠ i in atTop, ∃ j, (y (n,i)).scale = Chain.radius m L j
  filter_upwards [hv.aligned] with n hn
  exact hn.mono fun i hi => ⟨_,hi.2.1⟩

include hv in
theorem Visits.covers : Profile.CentralChart u y (atTop.curry atTop) := by
  intro N
  change ∀ᶠ n in atTop, ∀ᶠ i in atTop, Local (u (n,i)) (y (n,i)) N
  filter_upwards [hv.localBox,hv.grows.eventually (eventually_ge_atTop N)] with n hn hN
  filter_upwards [hn] with i hi
  exact ⟨(Critical.Cut.box_subset hN).trans hi.inside,fun z hz =>
    hi.cell z (Critical.Cut.box_subset (reach_mono _ _ hN) hz)⟩

include hv in
theorem Visits.boxes
    (ht : ∀ j, ∀ᶠ n in atTop, ∀ᶠ i in atTop, (u (n,i)).depth+1+j ≤ t n i)
    (hZ : ∀ᶠ n in atTop, ∃ N, ∀ᶠ j in atTop, (u (n,j)).layout.leaf.card = N)
    (hd : ∀ᶠ n in atTop, Tendsto (fun j => (u (n,j)).depth) atTop atTop)
    (he : ∀ i N, ∀ᶠ n in atTop, ∀ᶠ j in atTop, (u (n,j)).layout.Around i N) :
    Profile.Boxes u y (atTop.curry atTop) := by
  refine Profile.boxes hv.covers ?_ (Profile.deep_enough hZ hd) he
  intro j
  change ∀ᶠ n in atTop, ∀ᶠ i in atTop, (u (n,i)).depth+1+j ≤ (y (n,i)).height
  filter_upwards [hv.aligned,ht j] with n hn h₁
  filter_upwards [hn,h₁] with i hi hs
  rwa [hi.1]

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
