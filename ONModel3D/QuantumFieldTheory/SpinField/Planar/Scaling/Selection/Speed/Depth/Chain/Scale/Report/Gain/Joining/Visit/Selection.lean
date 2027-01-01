module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.GuardedTrial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Spatial.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Uniform

/-! Fix a single layout before choosing the tolerance, the channel and its survey. Every sufficiently small spectral margin admits the common physical model. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian Network Filter
open Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (sector sector_finite)
open Letter.Period.Magnetic.Placement (loss)
open Equator.Law (dimension)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

open Chain.Lookup.Symmetry.Interval.Leg (RoutedTrial SelectedTrial)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}

set_option maxHeartbeats 2400000
set_option maxRecDepth 6144
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

theorem selected_guard (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) :
    let Δ := dimension p Q
    let s := Flow.Spectrum.measured hν hS hp hw hQ
    let _ := s.system.finite 44
    ∃ (n m : ℕ) (_ : Nonempty (Fin n)) (e : OrthonormalBasis (Fin n) ℝ (low Q Δ 44))
      (u : OrthonormalBasis (Fin m) ℝ (sector s.system s.orthogonal 44))
      (l : Layout hν S p s e u),
      Flow.Room.Spacious l.first.frame l.first.tuning l.first.frame.bound ∧ l.Projected ∧ 64 ≤ l.R.val*l.A ∧
      ∃ ε₀ > (0:ℝ), ∀ ε ∈ Set.Ioc (0:ℝ) ε₀, ∀ η > (0:ℝ),
        ∀ᶠ σ in 𝓝[>] (0:ℝ), ∃ w : CutWidths l.a σ, SelectedTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) l w.outer ε η σ := by
  intro Δ s inst
  obtain ⟨n,m,hn,e,u,l,hroom,hl,hspan,htrial⟩ := trial_at_guard hν hS hp hw hQ
  obtain ⟨ε₀,hε₀,hchoose⟩ := choose_tolerance hν hS hp hw
  refine ⟨n,m,hn,e,u,l,hroom,hl,hspan,ε₀,hε₀,?_⟩
  intro ε hε η hη
  have hc : CanChoose ν S p ε := by
    intro A _ _ _ _ P j r v y hP hy
    exact hchoose (v := v) hP (hy.trans hε.2)
  filter_upwards [htrial ε hε.1 η hη] with σ hs
  obtain ⟨⟨w,θ,ht,hθ,hℓ⟩,hr⟩ := hs
  exact ⟨w,RoutedTrial.select l hc hl ht hθ hℓ hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
