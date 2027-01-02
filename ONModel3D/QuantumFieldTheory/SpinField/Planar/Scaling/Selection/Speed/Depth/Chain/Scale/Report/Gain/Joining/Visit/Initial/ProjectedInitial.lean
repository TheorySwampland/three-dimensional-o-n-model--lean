module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Moment.Certified

/-! Read the initial projected probability law at the precise slot used by the update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

open MeasureTheory Critical Reference Network Network.Flow Finset
open Critical (Spacing)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Initial (Tested)
open Letter.Period.Magnetic.Initial.Window (View encoded integrate)
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Stress.Multiple.Expansion.Window (placeTest placeTest_apply Block)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Slot (Mass)
open scoped Classical
variable {κ A : Type} {F : Frame κ} {u d : ℝ} {μ : FieldLaw 2} (hμ : Stress.ConformalLaw μ d)
    (hA : 1 ≤ F.protect) (hp : 0 < u) (hu : u < 1/2) (θ : Wide) (o : F.Tables)

variable [Fintype A] (T : Reader A)
open Letter.Period.Magnetic.Initial (Admissible Represents)
open Letter.Period.Magnetic.Initial.Moving (Bounded Certified Realized)
open Letter.Packet.Field.Symmetry (Covariant)
open Recovery.Letter.Restart.Symmetry (Group3)
variable {q : ℝ} {G : Initial.Layout F u q} {K : Interaction.Kernel 2}
    {Y : A → Mass F u} {ρ : Group3 →* Equiv.Perm A}

variable [MeasurableSpace A] [MeasurableSingletonClass A]

include hμ in
theorem projected_initial {x : Network.Table.Map F.Tone} (hw : Initial.Admissible F θ d)
    (hr : Certified G θ d Y T) (hc : Covariant ρ T) (ho : Spherical.SignedLaw μ)
    (hx : Probe.Ordinary θ (F.put o θ.width x) K d) (hs : Mobius.Table.Symmetric K)
    (hm : RepresentsCompactMoments μ K) (hprod : Collision.HasProducts μ) :
    T.initial μ = Cylinder.cylinder hA hp hu θ o x (Initial.Orbit.project ρ Y) := by
  have h := measured_projection hA hu θ (F.put o θ.width x) T hw hr hc ho hx hs hm hprod
  refine (cylinder_initial hμ hA hp hu θ _ T h).trans ?_
  funext V a
  unfold Cylinder.cylinder Cylinder.read
  rw [F.put_slice]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
