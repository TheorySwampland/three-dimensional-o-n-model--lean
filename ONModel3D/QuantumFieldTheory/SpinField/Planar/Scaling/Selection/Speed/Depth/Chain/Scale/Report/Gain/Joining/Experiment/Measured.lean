module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Model.Definition

/-! The grouped sensor of each accepted window gives the seed model for
any corrected upper rules on those same trials. -/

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
    {K : ι → ℕ → Site → Word A m → Law A}

namespace Profile

variable (hν : IsFreeBoundaryState betaChi ν)
    (K : ι → ℕ → Site → Word A m → Law A)
    (y : ∀ j, Profile ν r κ η (u j).depth)

def model : Seed.Model (Sample.family r.kernel u hν K) κ where
  L j := combine (extent m (u j).depth) (y j).scale
  P j := (Recovery.Layer.Band.Tree.iterate (fun _ => r.kernel) (y j).sensor (u j).depth).output
  q j := (y j).law
  δ _ := η
  reported j := (y j).reported

theorem covers (he : (Sample.family r.kernel u hν K).Expands l)
    (hc : Central (u := u) y l) : (model (u := u) hν K y).Covers l := by
  intro v R
  obtain ⟨n,hn⟩ := (StatisticalMechanics.eventually_subset_box (Trace.window R v)).exists
  have hm (i : Site) (hi : i ∈ box R) : v+i ∈ box n :=
    hn ((StatisticalMechanics.mem_move _ _).mpr hi)
  filter_upwards [hc n,he.base n] with j hj h₁
  let a := u j
  have hs := a.readers.plane a.boundary (fun _ _ => r.kernel) a.separate
    (y j).chain.base.repeated (fun i hi => h₁ (hm i hi)) hm hj r.kernel
  exact ⟨hs.room,hs.inner,hs.remote⟩

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
