module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Mode

/-! Evaluate the actual placed columns under an arbitrary bounded exterior test. The hypothesis on the measured coefficients is pointwise on the same retained finite set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Critical NonGaussian Network Network.Flow MeasureTheory Finset
open Equator.Rigid (normalizedLaw normalizedKernel)
open Network.Eliminate (low)
open Acceleration.Support (Fiber)
open Letter.Period.Magnetic (N)
open Zoom (bareCost bare_high)
open Frontier.Letter.Pairing (complexity)
open Slot (price price_pos)
open Closure (pairing)
open QFTInfra.Foundation (Point)
open Recovery.Strong.Magnetic (Window info)
open scoped Classical

variable {κ : Type} {F : Frame κ} {V : Finset Site} {r α c : ℝ}
    {θ : Wide} {u : ℝ} {O : Set (Point 2)} {Q : FieldLaw 2} {Z : Field 2 → ℝ}

open Network.Mobius.Table (Mesh)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hν : IsFreeBoundaryState betaChi ν}
    {m : Mesh ν S p Q 1} {Δ d l D H q : ℝ} [FiniteDimensional ℝ (low Q Δ l)]
    {η : Wide} {X : Calibration.High.Supply κ Q Δ l d u η}
    (h : Free.Certificate hν m X D H q c)
    {ℓ : ℕ} (hs : (Slot.scale X.F ℓ).val/2 < 1/2)
    {v : Input X.F (Slot.scale X.F ℓ).val V → Field 2 → ℝ}
    (hv : ∀ w, Free.Measures hν m X D H q O ℓ
      (family X.F (Slot.scale X.F ℓ).property V w) (v w))

open Precision
open Closure (mode Evaluated)
open Reference (Reader)
open Recovery.Letter (Word)
open Letter.Period.Magnetic.Report (Grading)
open Precision.Chart.Child (word display)
open Acceleration.Support (slot)
variable {A : Type} [Fintype A]
    {σ : ℝ} {k n j : ℕ} {Y : A → Slot.Mass X.F u} {T : Reader A}
    {b : Mark.Book κ} (he : X.F.ends = b.ends)
    (hr : Acts (m := j) X σ θ Y T)
    (G : Grading X.F j)
    (ho : Outside V O)
    {f : Window O} {a : ℂ}
    {g : Letter.Period.Magnetic.Initial.Layout X.F (3/8) (1/4)}
    (hp : Span X.F ℓ V k) (hc : Span.Covers f V Δ k g)

open Experiment.Reading (groupedReader)
open Acceleration.Support (toSlot)

open Precision.Chart.Child (word)
variable {U : ℝ} (b₀ : Zoom.Columns (Word A j) X.F U (Slot.scale X.F ℓ).val θ)

include h hr he ho in
set_option maxHeartbeats 1200000 in
theorem actuation
    (hb : ∀ w, Visit.Same θ X.o X.valid.fit.one b₀.small
      (toSlot (Slot.scale X.F ℓ).val (b₀.column w))
      (toSlot (Slot.scale X.F ℓ).val (word ℓ G X.h.upper X.valid.fit.one θ Y w)))
    (hz : Measurable[info O] Z) (hz' : ∀ ω, |Z ω| ≤ 1)
    (x : ↥V → Word A j) (p₀ : Table.Map (Fiber X.F U (Slot.scale X.F ℓ).val V))
    (hp₀ : ∀ w, ∃ f, Free.Measures hν m X D H q O ℓ w.val f ∧
      Slot.price X.F θ.val w.val * p₀ w = X.m.a ^ Flow.count w.val.2 *
        ∫ ω, Z ω * f ω ∂(normalizedLaw Q).toMeasure) :
    N.eval _ (b₀.placed V x) p₀ =
      ∫ ω, (∏ i : ↥V, ((groupedReader T Δ j).sensor.read ω i.val).mass (x i)) *
        Z ω ∂(normalizedLaw Q).toMeasure := by
  let L := Acceleration.Start.layout X.F b₀.pos b₀.lower V.equivFin.symm
  choose v hv hm using fun w => hp₀ (L.assemble w)
  have hmeas : ∀ w, Free.Measures hν m X D H q O ℓ
      (family X.F (Slot.scale X.F ℓ).property V w) (v w) := hv
  let y := inputs (b₀.column ∘ x)
  have hi := integrals h b₀.small hmeas θ (field_square Δ j T x (normalizedLaw Q))
  obtain ⟨P,hP,hP'⟩ := hi.extend y (evaluated_mode h b₀.small hmeas he hr G ho b₀.column hb x) hz
    zero_le_one hz'
  obtain ⟨Q₀,hQ₀,hq₀⟩ := placed_entry b₀ x p₀
  have heq : Q₀ = P := by
    apply Table.ext
    intro w
    refine mul_left_cancel₀ (charge_pos θ w).ne' ?_
    rw [hq₀,hP,paid_pair]
    exact hm w
  rw [hQ₀,heq]
  exact hP'.trans (integral_congr_ae (.of_forall fun _ => mul_comm _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
