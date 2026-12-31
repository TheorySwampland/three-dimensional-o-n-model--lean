module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Scale

/-! The same finite run supplies the true grouped sensor at each
uncorrected layer. Its radius agrees with the geometric radius of
the corresponding private mother. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Raw (Draw Evidence Probe Weight)
open Frontier.Letter.Physical (daughter extract common feed stopped)
open Experiment (Layout)
open Recovery.Letter (Word)
open scoped Classical

variable {B U : Type} {m : ℕ} {L : Layout m} {b : U → B}
    {x y : Draw L.region (L.State B U)} {i j : L.Index}
    {z : ↥L.nodes}


open Sensor (board parent pins children label cell pixel)
open History (Stage grade Disclosure)

variable {σ : Sensor L} {s : List (Stage (Word B m × U))}
    {T : Type} {t : T}
open Issue (one source)
open StatisticalMechanics
open Carrier MeasureTheory NonGaussian
open UniqueCFT.Report (Law)
open Experiment (Rows PricesAt Independent)
open Frontier.Letter.Physical (indexDecidable below below_closed below_pairwise mem_below
  independent originalAt daughterLaw feed_mean)
open Carrier.Balance (Image attach)
open LayerBridge.Exterior (read)
open Lottery (Table family full Factors)

variable [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U}
    {G : Balance.Book (Word B m) U}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {N k ℓ : ℕ} {P : Recovery.Letter.Sensor (Word B m) 0 ℓ}
    {a : Stage (Word B m × U)} {δ : ℝ}


open Stress.Fixed.Construction.Mesh.Root.Block (index tile)
open History (atIndex)
variable {s₀ : List (Stage (Word B m × U))} {j₀ : Fin s₀.length}
    {q : Spot L s₀.length} {θ : ↥(box N) → ↥L.nodes}
    {i₀ : ↥(box N)} {t₀ : ℕ}

namespace Spot


open Joining.Seed
open Passage.Cover (Canonical)
open Real (exp)


open Experiment (Placed ValidRun)
open Recovery.Layer.Band.Tree (grouped combine width_combine extent width_extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Frontier.Letter.Physical (at_leaf at_parent original_placed)

variable {h n : ℕ} {r : Rows L B} {κ : ℝ} {p : Reference.Letters B}
    {Q : Recovery.Letter.Sensor B 0 ℓ} {θ : ↥(box N) → ↥L.nodes}

theorem cell_radius (m ℓ i : ℕ) :
    Layout.radius m ℓ (i+1) = combine (extent m i) ℓ := by
  have h : width (Layout.radius m ℓ (i+1)) = width (combine (extent m i) ℓ) := by
    rw [Layout.radius_width,width_combine,width_extent]
  unfold width at h
  omega

def roots (ha : ∀ z ∈ box N, (h,z) ∈ L.nodes) (i : ↥(box N)) : ↥L.nodes :=
  ⟨(h,i.val),ha _ i.property⟩

theorem roots_inj (ha : ∀ z ∈ box N, (h,z) ∈ L.nodes) : Function.Injective (roots ha) :=
  fun _ _ he => Subtype.ext (congrArg Prod.snd (congrArg Subtype.val he))

theorem placed_sensor (hr : ValidRun ν ρ κ δ n p Q)
    (ha : ∀ z ∈ box N, (h,z) ∈ L.nodes) (hn : h ≤ n)
    (hp : ∀ z ∈ box N, Placed r ρ.kernel Q h z) :
    ∃ P : Recovery.Letter.Sensor (Word B m) 0 (Layout.radius m ℓ (h+1)), ρ.Valid P δ ∧
      ∀ σ i, daughterLaw ρ.kernel r (read L.region σ) (roots ha i) = P.read σ i.val := by
  cases h with
  | zero =>
    exact ⟨grouped Q m,hr.zero,fun σ i => at_leaf (hp _ i.property) (ha _ i.property) σ⟩
  | succ i =>
    rw [Layout.radius,cell_radius]
    exact ⟨grouped (Recovery.Layer.Band.Tree.iterate (fun _ => ρ.kernel) Q i).output m,
      hr.step i hn,fun σ j => at_parent (hp _ j.property) (ha _ j.property) σ⟩

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
