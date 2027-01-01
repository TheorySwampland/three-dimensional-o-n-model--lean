module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Result

/-! At a fixed offset every ultrafilter limit of the actual potential is the stationary top potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin

open Filter Reference Critical NonGaussian
open Letter.Packet.Field (Model)
open Chain.Scale.Cap.Physical (Stationary)
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {ν : Collision.State} {L : LatticeFamily} {p : RealTest}

open Actual Actual.Cylinder
open Chain.Scale.Report.Gain.Carrier.Contact (Follows)
open Actual.Update.Ring (Physical Step)

variable [TopologicalSpace A] [DiscreteTopology A] {U : Ultrafilter ℕ}
    {μ : Collision.State} {η : ℝ} (z : Stationary v)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem cylinder (hν : IsFreeBoundaryState betaChi ν)
    (hL : IsRawField L) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν L p)
    {y : Fin z.rank → ℝ}
    (a : Data v z.coordinates.detector (z.setup.orthonormalBasis.toBasis.equivFunL.symm y) U)
    (hu : Physical μ η)
    (he : ∀ j, ∀ᶠ s in U, Step μ v.interior (a.base j s) (a.next j s) η) (j : ℤ) :
    Follows U (a.base j) v.q (a.vec 0 j) (z.setup.potential y).val := by
  obtain ⟨g⟩ := a.profile
  obtain ⟨T,_,hT⟩ := Letter.Packet.select Unit v.estimates v.screen v.homogeneous
  have hb (i : ℤ) : Bridge v U (a.base i) (a.next i) μ η :=
    ⟨a.prob i,a.next_base i,hu,he i⟩
  have ht : Station v T := ⟨Posterior.limit v hT,Posterior.potential v hT⟩
  have hsol := g.solution hb ht hT
  have hr := ray z hν hL hp hQ hsol (Profile.calibrated z.setup.orthonormalBasis.toBasis g) j
  rw [← hr,g.h_coeff j 0]
  exact g.field 0 j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin
end
