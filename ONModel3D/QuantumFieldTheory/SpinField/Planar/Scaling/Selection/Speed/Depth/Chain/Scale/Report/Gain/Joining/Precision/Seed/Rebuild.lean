module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Evidence

/-! A new coordinate system changes the center graph. Reconstruct
the fields with exactly the old physical seed on the old channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian Reference
open Letter Letter.Packet.Field Letter.Period
open Annulus.Symmetry (fixedEigen)
open Selection.Return.Local.Smooth (Available)
open Equator.Law (dimension)
open Radial.Magnetic
open scoped Matrix

open Network.Eliminate (low)
open Letter.Period.Magnetic.Short.Free (Fields physical_fields)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {B : OrthonormalBasis (Fin r) ℝ (fixedEigen v.system v.orthogonal 3)}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

theorem CanChoose.rebuild {ε ε₀ σ : ℝ} (hc : CanChoose ν S p ε₀)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hΔ : Δ = dimension p Q) (hσ : 0 < σ) (hgap : Δ + 4*σ < 3/2)
    (hl : low Q Δ (Δ+4*σ) = low Q Δ Δ)
    (he : ε ≤ ε₀) (hv : Meet.Restart.Tagged.Visits ν ε v.interior v.q)
    (s : Stationary v) (W : Fields s.coordinates (Δ+2*σ))
    (y : OrthonormalBasis (Fin r) ℝ (fixedEigen v.system v.orthogonal 3)) :
    s.rank = r ∧ ∃ (z : Design v y) (W' : Fields z.coordinates (Δ+2*σ)),
      W'.seed = W.seed := by
  subst Δ
  obtain ⟨z⟩ := hc (v := v) hQ he hv s.inner s.outer y
  obtain ⟨W',heq⟩ := physical_fields z.coordinates W.seed hν hS hp hQ hw hσ hgap hl
    rfl z.direction s.outer s.inner z.available
  exact ⟨s.rank_eq y,z,W',heq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
