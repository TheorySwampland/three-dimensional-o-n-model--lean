module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Acts
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Print
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Certificate
import Mathlib.Tactic.NormNum

/-! Identify the exact grouped sensor of every passive assignment against the graph already present at the same field sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin

open Network Network.Flow Critical NonGaussian MeasureTheory Finset
open QFTInfra.Foundation (Point)
open Reference (Reader)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Recovery.Letter (Word)
open Equator.Rigid (normalizedLaw)
open Network.Mobius.Table (Mesh)
open Network.Eliminate (low)
open Letter.Period.Magnetic.Report (Grading)
open Acceleration.Support (Fiber toSlot)
open Slot (Mass Local shrinkBy)
open Placed (Span)
open Precision
open Precision.Chart.Child (packed packed_lt)
open Experiment.Reading (groupedReader)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p₀ d u σ u₁ c D H q : ℝ} [FiniteDimensional ℝ (low Q Δ p₀)]
    {θ η : Wide} {X : Calibration.High.Supply κ Q Δ p₀ d u η}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {M : Mesh ν S p Q 1}
    {b : Mark.Book κ} {j N ℓ : ℕ} {V Y : Finset Site}
    {A : Type} [Fintype A] {U : A → Mass X.F u} {T : Reader A}
    {O : Set (Point 2)} {z : Field 2 → ℝ}
    (he : X.F.ends = b.ends) (h : Free.Certificate hν M X D H q c)
    (hr : Acts (m := j) X σ θ U T) (G : Grading X.F j)
    (w : Fiber X.F u₁ (Slot.scale X.F ℓ).val Y)
local notation "s₀" => Precision.Chart.Child.inside j u
local notation "r₀" => Subtype.val (Slot.scale X.F ℓ)
local notation "w₀" => Subtype.val (Free.rescale w)

include he h hr in
set_option maxHeartbeats 1300000 in
theorem sensor (hq : Span X.F ℓ V N)
    (hl : Slot.ValidLocal X.F (3/8) (shrinkBy (Recovery.Letter.Bump.mesh N) w₀))
    (ho : Contains V s₀ O)
    (hx : Shields X.F s₀ V w₀)
    (hc : Free.Clear X.F.ratio.val (Free.data w₀) O)
    (hz : Free.Measures hν M X D H q O ℓ w.val z) (p₁ : ↥V → Word A j) :
    Visit.test θ X.o X.valid.fit.one (by norm_num : (3:ℝ)/8 < 1/2)
      (shrinkBy (Recovery.Letter.Bump.mesh N) w₀)
      ((tighten hq.layout (packed_lt (m := j) ℓ X.h.upper).le).product
        θ X.valid.fit.one (aperture ℓ X.F j X.h.upper)
        (fun i => toSlot r₀ (packed ℓ G X.h.upper X.valid.fit.one θ U
          (p₁ (V.equivFin.symm i))))) =
      X.m.a ^ Flow.count w.val.2 *
        Zoom.signedMass (groupedReader T Δ j).sensor (normalizedLaw Q) V z p₁ := by
  let R := Visit.test θ X.o X.valid.fit.one (by norm_num : (3:ℝ)/8 < 1/2)
    (shrinkBy (Recovery.Letter.Bump.mesh N) w₀)
  have hw : Letter.Period.Magnetic.Initial.Place.Valid X.F w₀ :=
    ⟨(Free.rescale w).property.1,(Free.rescale w).property.2.1⟩
  have hv := Free.measured_valid X.valid.sound (Free.rescale w)
  have hp := measured h.raw h.probe h.estimate X.F.ratio.property hv hz hc
    hr.1.regular.products (X.m.a ^ Flow.count (w₀).2)
  have hk := keeps (X := X) (θ := θ) (by norm_num : (3:ℝ)/8 < 1/2) hx hl
  have hh := hr.2 V N s₀ O _ _ (3/8) (by norm_num) R ho hp
    (Visit.tested ..) hk (prints he (by norm_num) hr.1.fixed hq.period hw hx)
  refine (field_read hr.1.law θ X.valid.fit.one X.h.upper X.o hr.1.fixed G hq
    R hk hh hp.measurable p₁).trans ?_
  rw [Zoom.signedMass,← integral_const_mul,Free.rescale_count]
  exact integral_congr_ae (.of_forall fun _ => mul_left_comm ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin
end
