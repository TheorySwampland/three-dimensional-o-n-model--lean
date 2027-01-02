module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Moment.Square.Turn

/-! One free coordinate in the presence of a polynomial product and a
square-integrable exterior density, before or after projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving

open MeasureTheory Network Network.Flow Finset Critical
open Flow.Slot (Local Mass)
open Reference (Reader)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u q d : ℝ}
    {η : Wide} {g : Layout F u q} {μ : FieldLaw 2}
    {Y : A → Mass F u} {T : Reader A} {H Z : Field 2 → ℝ}
    {v : Field 2 → Field 2} {L : Table.Map (Local F u)}

open Recovery.Letter.Restart.Symmetry (Signed Group3)
open Letter.Packet.Field.Symmetry (Covariant)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (SignedLaw)
variable {ρ : Group3 →* Equiv.Perm A}

theorem square_coordinate_view (hw : Admissible F η d) (hr : Certified g η d Y T)
    (hm : Bounded q μ) (a : A) (hv : MeasurePreserving v μ.toMeasure μ.toMeasure)
    {f : Mass F u → ℝ} (hf : Tested f) (hH : Moments μ H) (hZ : MemLp Z 2 μ.toMeasure)
    (hp : ∀ p : Polynomial q,
      f (p.mass g hw) = ∫ ω, p.value (v ω) * (H ω * Z ω) ∂μ.toMeasure) :
    f (Y a) = ∫ ω, (T.law (v ω)).mass a * (H ω * Z ω) ∂μ.toMeasure :=
  Square.ReaderPair.coordinate hw (Square.certified hr hm) a hv hf hH hZ hp

theorem projected_square_coordinate_view (hw : Admissible F η d) (hr : Certified g η d Y T)
    (hc : Covariant ρ T) (ho : SignedLaw μ)
    (hm : Bounded q μ) (a : A) (hv : MeasurePreserving v μ.toMeasure μ.toMeasure)
    {f : Mass F u → ℝ} (hf : Tested f) (hH : Moments μ H) (hZ : MemLp Z 2 μ.toMeasure)
    (hp : ∀ p : Polynomial q,
      f (p.mass g hw) = ∫ ω, p.value (v ω) * (H ω * Z ω) ∂μ.toMeasure) :
    f (Initial.Orbit.project ρ Y a) = ∫ ω, (T.law (v ω)).mass a * (H ω * Z ω) ∂μ.toMeasure :=
  Square.ReaderPair.coordinate hw ((Square.certified hr hm).projected hc ho) a hv hf hH hZ hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving
end
