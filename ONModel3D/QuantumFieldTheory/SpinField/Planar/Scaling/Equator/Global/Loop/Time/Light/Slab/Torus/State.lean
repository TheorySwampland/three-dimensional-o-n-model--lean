module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.TorusLimit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! Fixed windows in growing periodic quotients converge to the critical free law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Torus

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open scoped Topology

theorem state {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {ι : Type*} {l : Filter ι} {G : ι → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
    (p : ∀ i, Site →+ G i) (hp : ∀ S : Finset Site, ∀ᶠ i in l, Set.InjOn (p i) (S : Set Site)) :
    Tendsto (fun i => torusState 2 betaChi (p i)) l (𝓝 ν) :=
  tendsto_torus_of_stationary_unique (NonGaussian.Threshold.state_of_free hν).unique tendsto_const_nhds hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Torus
end
