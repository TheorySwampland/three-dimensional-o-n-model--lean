module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Rooms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Profile

/-! On the actual central chart, bottom pixels use the exact physical tile
and the raw sensor from the accepted window. The raw region covers all tiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open StatisticalMechanics NonGaussian
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine extent child)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open LayerBridge.Exterior (read)
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] {m i k N : ℕ} {ι : Type}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {l : Filter ι}
    {H : Word A m → Law A} {β : Group3 →* Equiv.Perm A}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : Tier.Route A (Word A m)} {κ η : ℝ} {u : ι → Sample A m}
    {K : ι → ℕ → Site → Word A m → Law A}

open Stress.Fixed.Construction.Mesh.Root.Block (tile)

namespace Profile

variable {a : Sample A m} {c : Profile ν r κ η a.depth}

structure Local (a : Sample A m) (c : Profile ν r κ η a.depth) (n : ℕ) : Prop where
  inside : box n ⊆ a.layout.leaf
  cell : ∀ z ∈ box (reach m (a.depth+1) n),
    ∀ hz : z ∈ (a.layout.grow (a.depth+1)).leaf, ∀ d,
    a.readers.pins (⟨z,hz⟩,d) = tile 0 c.scale (child m z d) ∧
      ∀ σ, a.readers.law (⟨z,hz⟩,d) σ = c.sensor.read σ (child m z d)

namespace Local

variable {n : ℕ} (h : Local a c n)

include h in
theorem room : box (reach m (a.depth+1) n) ⊆ (a.layout.grow (a.depth+1)).leaf :=
  a.layout.contains _ h.inside

include h in
theorem region :
    box (combine (combine (reach m (a.depth+1) n) m) c.scale) ⊆
      (a.layout.grow (a.depth+1)).region := by
  intro x hx
  obtain ⟨z,hz,d,hd⟩ := Layout.factor hx
  apply a.readers.inside (⟨z,h.room hz⟩,d)
  rwa [(h.cell z hz (h.room hz) d).1]

include h in
theorem agrees (z : Site) (hz : z ∈ box (reach m (a.depth+1) n)) :
    a.readers.Agrees c.sensor z :=
  fun hm d => ⟨(h.cell z hz hm d).1.ge,(h.cell z hz hm d).2⟩

include h in
theorem reading (D : ℕ → Site → Word A m → Law A)
    (z : ↥(a.layout.grow (a.depth+1)).leaf) (hz : z.val ∈ box (reach m (a.depth+1) n))
    (d : ↥(box m)) (σ : SpinConfiguration 2) :
    (a.restart r.kernel D).rows.sensor z d (read _ σ) =
      c.sensor.read σ (child m z.val d) :=
  (a.readers.exact_read a.boundary (fun _ _ => r.kernel) z d σ).trans ((h.cell _ hz z.property d).2 σ)

end Local

def CentralChart (u : ι → Sample A m) (y : ∀ j, Profile ν r κ η (u j).depth)
    (l : Filter ι) : Prop :=
  ∀ n, ∀ᶠ j in l, Local (u j) (y j) n

theorem CentralChart.central {y : ∀ j, Profile ν r κ η (u j).depth}
    (h : CentralChart u y l) : Central (u := u) y l :=
  fun n => (h n).mono fun _ hv => hv.agrees

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
