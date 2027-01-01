module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Selection

/-! First choose the short ordinary template, including its period
and protection. Then take the actual alphabet with any required
pair of tolerances, using the same small spectral parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian Network Filter
open Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Letter.Period.Magnetic.Placement (loss)
open Equator.Law (dimension)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

open Chain.Lookup.Symmetry.Interval.Leg (RoutedTrial routed_trial)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}

set_option maxHeartbeats 1400000 in
theorem trial_at_reserve (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) :
    let Δ := dimension p Q
    let s := Flow.Spectrum.measured hν hS hp hw hQ
    let _ := s.system.finite 44
    ∃ (n m : ℕ) (_ : Nonempty (Fin n)) (e : OrthonormalBasis (Fin n) ℝ (low Q Δ 44))
      (u : OrthonormalBasis (Fin m) ℝ (sector s.system s.orthogonal 44))
      (l : Layout hν S p s e u),
      Flow.Room.Spacious l.first.frame l.first.tuning l.first.frame.bound ∧
      ∀ ε > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ σ in 𝓝[>] (0:ℝ),
        Nonempty (CutWidths l.a σ) ∧ RoutedTrial hν hS hp hQ hw ε η l.a σ := by
  intro Δ s inst
  obtain ⟨n,m,hn,e,u,l,hroom,hwid⟩ := reserve hν hS hp hw hQ
  refine ⟨n,m,hn,e,u,l,hroom,?_⟩
  intro ε hε η hη
  filter_upwards [hwid,routed_trial hν hS hp hQ hw hε hη l.depth] with σ h hk
  obtain ⟨_,_,_,w,b,hpos,hsmall,hloss,hhalf,hstrict,hwide,hbudget⟩ := h
  exact ⟨⟨⟨w,b,hpos,hsmall,hhalf,hstrict,hwide,hbudget,hloss⟩⟩,hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
