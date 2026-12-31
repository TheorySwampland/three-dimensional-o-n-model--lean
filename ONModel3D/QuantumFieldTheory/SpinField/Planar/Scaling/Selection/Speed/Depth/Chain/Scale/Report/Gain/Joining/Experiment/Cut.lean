module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Prior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Regroup

/-! On the central chart the conditional word probabilities are the grouped
readings at the restart cut, including their original joint law. -/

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

open Recovery.Layer.Band.Tree (grouped iterate)
open Stress.Fixed.Construction.Mesh.Root.Block (center region)
open Seed.Extract (Plane place)

namespace Profile.Local

variable {a : Sample A m} {c : Profile ν r κ η a.depth} {S : Finset Site}

theorem cut (h : Local a c N) {z : Site} (hz : z ∈ box N) (σ : SpinConfiguration 2) :
    (a.base r.kernel).start r.kernel (read a.layout.region σ) z =
      (grouped (Recovery.Layer.Band.Tree.iterate (fun _ => r.kernel) c.sensor a.depth).output m).read σ z := by
  have hz₁ : ∀ i ∈ box N, (0:Site)+i ∈ box N := by simp
  have he := a.readers.plane a.boundary (fun _ _ => r.kernel) a.separate c.chain.base.repeated
    (fun i hi => h.inside (hz₁ i hi)) hz₁ h.agrees r.kernel
  rw [Rows.start,dite_eq_left (h.inside hz)]
  refine congrArg Law.array (funext fun d => ?_)
  have hs : Seed.Reading.shift m (combine (extent m a.depth) c.scale) 0 σ = σ := by
    funext i
    simp [Seed.Reading.shift,Stress.Fixed.Construction.Mesh.Root.Block.center,StatisticalMechanics.shift]
  have hu : place he.room ⟨z,hz⟩ = ⟨z,h.inside hz⟩ := Subtype.ext (zero_add z)
  have hr := he.inner ⟨z,hz⟩ d σ
  rw [hs,hu] at hr
  exact hr

theorem moment (h : Local a c N) (hs : S ⊆ box N) (x : ↥S → Word A m) :
    a.moment ν r.kernel S x = entries c.law (Stress.Fixed.Construction.Mesh.Root.Block.region 0 m S) ((Trace.pack m S).symm x) := by
  let P := (Recovery.Layer.Band.Tree.iterate (fun _ => r.kernel) c.sensor a.depth).output
  have hl : Trace.signalLaw ν P = c.law := c.reported.draw
  rw [← hl,← Trace.grouped_entries,Trace.signal_entries]
  refine integral_congr_ae (.of_forall fun σ => prod_congr rfl fun i _ => ?_)
  exact congrArg (fun q : Law (Word A m) => q.mass (x i)) (h.cut (hs i.property) σ)

end Profile.Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
