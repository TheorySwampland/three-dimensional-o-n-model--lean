module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Moment.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Moment.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Projected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Ordinary

/-! The measured initial cylinder at the perturbed field comes from precisely the certified row chosen before the trial. -/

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
local notation "R" => Cylinder.read hA hu θ o (F.slice o θ.width)

theorem measured_start (hw : Initial.Admissible F θ d) (hr : Realized G θ d Y T μ)
    (hx : Probe.Ordinary θ o K d) (hs : Mobius.Table.Symmetric K)
    (hm : RepresentsCompactMoments μ K) (hp : Collision.HasProducts μ) :
    Measures θ hA hu R d μ Y T vacant.value := by
  have hb : Emits θ R d K vacant := by
    intro w hw'
    rw [Cylinder.read_point,F.put_slice,vacant_integral,mul_one]
    exact hx _ ⟨w.property.1,w.property.2.1⟩ hw'
  have he := Bounded.of_ordinary G hA hu hx hs hw hm hp
  exact measured_of_moving θ hA hu R hw hr he hs hm vacant_compact
    (cylinder_tested hA hu θ o) hb

theorem measured_projection (hw : Initial.Admissible F θ d) (hr : Certified G θ d Y T)
    (hc : Covariant ρ T) (ho : Spherical.SignedLaw μ)
    (hx : Probe.Ordinary θ o K d) (hs : Mobius.Table.Symmetric K)
    (hm : RepresentsCompactMoments μ K) (hp : Collision.HasProducts μ) :
    Measures θ hA hu R d μ (Initial.Orbit.project ρ Y) T vacant.value :=
  measured_start hA hu θ o T hw (hr.projected hc ho) hx hs hm hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
