module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.GuardedWidth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Selection
import Mathlib.Tactic.Linarith

/-! The routed trial and all choices of width preserve the same
large template clearance, independently of the later frequency tests. -/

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

open Chain.Lookup.Symmetry.Interval.Leg (RoutedTrial routed_trial)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}

set_option maxHeartbeats 1400000 in
theorem trial_at_guard (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) :
    let Δ := dimension p Q
    let s := Flow.Spectrum.measured hν hS hp hw hQ
    let _ := s.system.finite 44
    ∃ (n m : ℕ) (_ : Nonempty (Fin n)) (e : OrthonormalBasis (Fin n) ℝ (low Q Δ 44))
      (u : OrthonormalBasis (Fin m) ℝ (sector s.system s.orthogonal 44))
      (l : Layout hν S p s e u),
      Flow.Room.Spacious l.first.frame l.first.tuning l.first.frame.bound ∧ l.Projected ∧ 64 ≤ l.R.val*l.A ∧
      ∀ ε > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ σ in 𝓝[>] (0:ℝ),
        (∃ w : CutWidths l.a σ, ∃ θ : Flow.Wide, w.outer.val < θ.val ∧
          θ.val ≤ 1/10 ∧ loss l.first.frame θ.val ≤ σ) ∧ RoutedTrial hν hS hp hQ hw ε η l.a σ := by
  intro Δ s inst
  obtain ⟨n,m,hn,e,u,l,hroom,hl,hspan,hwid⟩ := width_at_guard hν hS hp hw hQ
  refine ⟨n,m,hn,e,u,l,hroom,hl,hspan,?_⟩
  intro ε hε η hη
  exact hwid.and (routed_trial hν hS hp hQ hw hε hη l.depth)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
