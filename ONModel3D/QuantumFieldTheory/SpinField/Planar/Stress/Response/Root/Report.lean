module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Extract

/-! A physical root evaluated on the retained noises. The shifted
spin prior is identical to the original one, so both centering and
the second moment commute with this change of coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Chain.Detector (joint)


variable {I : Type} [Fintype I] {ν : Grid.Law} {h : ℝ}

def report (ν : Grid.Law) (T : Grid.Table I) (u : Test) (w : ℝ)
    (p : Probe.Sample I) : ℝ :=
  let Y := Posterior.output T.signal p
  Chain.rooted T ν Y w (Probe.motion u) (Flux.boundary u.stream) 2 +
    Chain.rooted T ν Y w (Probe.motion u) (Flux.boundary u.stream) 3

theorem report_place (hν : IsFreeBoundaryState betaChi ν)
    (T : Grid.Table I) (a : Site) (hh : 0 < h) (M : ℝ)
    (o e : Point 2) (u : Test) (p : Probe.Sample I) :
    report ν (place T a h o e) u (h*M) p =
      strain ν M (exactWeight u.stream T h o e) T (Grid.report T (Posterior.shift a p.1) p.2) := by
  let Y := Grid.report T (Posterior.shift a p.1) p.2
  exact congrArg₂ (· + ·) (rooted_place hν T a hh M o e Y u.stream 2)
    (rooted_place hν T a hh M o e Y u.stream 3)

theorem mean_place (hν : IsFreeBoundaryState betaChi ν)
    (T : Grid.Table I) (a : Site) (hh : 0 < h) (M : ℝ)
    (o e : Point 2) (u : Test) (σ : SpinConfiguration 2) :
    Probe.mean (report ν (place T a h o e) u (h*M)) σ =
      root ν M (exactWeight u.stream T h o e) T (Posterior.shift a σ) :=
  integral_congr_ae (.of_forall fun ξ => report_place hν T a hh M o e u (σ,ξ))

theorem centered_place (hν : IsFreeBoundaryState betaChi ν)
    (T : Grid.Table I) (a : Site) (hh : 0 < h) (M : ℝ)
    (o e : Point 2) (u : Test) (σ : SpinConfiguration 2) :
    Grid.centered ν (Probe.mean (report ν (place T a h o e) u (h*M))) σ =
    Grid.centered ν (root ν M (exactWeight u.stream T h o e) T) (Posterior.shift a σ) := by
  simp only [Grid.centered, mean_place hν T a hh]
  exact congrArg (_ - ·) ((Posterior.shift_preserving hν a).integral_comp' _)

theorem report_two (hν : IsFreeBoundaryState betaChi ν)
    (T : Grid.Table I) (a : Site) (hh : 0 < h) (M : ℝ)
    (o e : Point 2) (u : Test)
    (hi : MemLp (fun p : Probe.Sample I => strain ν M (exactWeight u.stream T h o e) T
      (Grid.report T p.1 p.2)) 2 (joint ν I).toMeasure) :
    MemLp (report ν (place T a h o e) u (h*M)) 2 (joint ν I).toMeasure := by
  have hp : MeasurePreserving (Prod.map (Posterior.shift a) id)
      (joint ν I).toMeasure (joint ν I).toMeasure :=
    (Posterior.shift_preserving hν a).prod (MeasurePreserving.id _)
  exact (hi.comp_measurePreserving hp).ae_eq
    (.of_forall fun p => (report_place hν T a hh M o e u p).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
