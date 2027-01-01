module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Lowest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Install
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Outside

/-! The visits chosen by the outer schedule give the missing noncentral convergence of the actual spin trees on every realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

open Equator.Rigid (axialUnit normalizedLaw)
open NonGaussian
open Recovery.Strong.Mesh (field)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {c : Spacing} {m L : ℕ}
    {D : Field 2 → Field 2} {V : Set (Point 2)}

open Joining.Experiment (Sample)
open Experiment.Reading (tip shrink reciprocalWidth)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (child)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable [Nonempty A] {Y : Reader (Word A m)} {H : Word A m → Law A}
    {P : Decoder Index A} {Δ : ℝ} {k N : ℕ} {Z : Finset Site}
    {q : Sequence (normalizedLaw Q) Y} {z : Site}


theorem outside (hν : IsFreeBoundaryState betaChi ν) (hc : Stress.ConformalLaw Q Δ)
    {a : ℕ → Sample A m} {j : ℕ → ℕ} {ε : ℕ → ℝ}
    (d : Outer (normalizedLaw Q) Y k N Z)
    (hq : ∀ l, q.p l = bundle Δ m ((channel Δ H)^[l] P))
    (ht : Tendsto (fun i => (a i).depth+1) atTop atTop) (he : Tendsto ε atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, ∀ z, ∀ hz : z ∈ Z, ∀ hx : z ∉ box N,
      Assigned (a i) z P Δ (d z hz hx).image (sample hν S m L (j i)) ∧
      Checked ν.toMeasure (sample hν S m L (j i)) (shrink Δ m) q (d z hz hx)
        ((a i).depth+1) (ε i)) :
    Experiment.Reading.Outside hν S Q m L a H (install d) (shrink Δ m) Z N j := by
  intro X _ ρ _ π G hg z hz hx x
  have hh := h.mono fun i hi => hi z hz hx
  have e := diagonal (L := fun i σ => ((a i).readout H).read σ z) ht he
    (hh.mono fun i hi => hi.2)
    (hh.mono fun i hi => hi.1.exact (d z hz hx) hq)
  have hv := e.vanishes hg (Experiment.Reading.preserving hc m) (pulls_shrink Δ m)
    (fun i y => ((a i).readout H).measurable z y) x
  simp only [external d hz hx,Function.comp_apply]
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
