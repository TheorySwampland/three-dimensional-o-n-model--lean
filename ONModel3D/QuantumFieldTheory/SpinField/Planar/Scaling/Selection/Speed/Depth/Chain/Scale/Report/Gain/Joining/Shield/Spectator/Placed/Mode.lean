module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Wave
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Fusion

/-! One common trigonometric input mass works first on the charged atom and then on the entire displayed word. Both evaluations have the original tensor denominator. -/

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

include h hs hv he hr ho in
set_option maxHeartbeats 800000 in
theorem evaluated_mode
    (A₀ : Word A j → Acceleration.Support.Space X.F ((Slot.scale X.F ℓ).val/2)
      (Slot.scale X.F ℓ).val {0})
    (hb : ∀ w, Visit.Same θ X.o X.valid.fit.one hs
      (toSlot (Slot.scale X.F ℓ).val (A₀ w))
      (toSlot (Slot.scale X.F ℓ).val (word ℓ G X.h.upper X.valid.fit.one θ Y w)))
    (x : ↥V → Word A j) (f : Window O) (a : ℂ) (ha : ‖a‖ ≤ 1) :
    Evaluated (normalizedLaw Q)
      (inputs (A₀ ∘ x))
      (paid (Slot.scale X.F ℓ).property θ X.m.a v) (field Δ j T x) (mode f a) := by
  obtain ⟨k,hp,g,hc⟩ := Span.select f G X.valid.fit.one hr.dimension ℓ ho Δ
  obtain ⟨M,hM⟩ := series hc hr.admissible hr.regular hr.margin hr.positive hr.small hr.loss ha
  let y := A₀ ∘ x
  let R := outer X.valid.fit.one g.small θ X.o M
  obtain ⟨P,hP,hp₀⟩ := display_entry ℓ θ X.valid.fit.one hs hp.layout R
    (tested X.valid.fit.one g.small θ X.o M) y
  refine ⟨P,fun w => ?_,?_⟩
  · refine mul_left_cancel₀ (charge_pos θ w).ne' ?_
    rw [hp₀]
    unfold R
    rw [outer_eq]
    refine hM _ _ _ (paid_square hv θ w) (fun n k => ?_)
    rw [← outer_eq]
    exact marked_component h hv he hr ho hp hc w k
  rw [← hP]
  let U := hp.layout.product θ X.valid.fit.one hs
    (toSlot (Slot.scale X.F ℓ).val ∘ y ∘ V.equivFin.symm)
  change outer X.valid.fit.one g.small θ X.o M U = _
  rw [outer_eq,← one_mul (pairing _ _ _)]
  refine hM _ _ _ (field_square Δ j T x _) (fun n l₀ => ?_)
  rw [← outer_eq,one_mul]
  have ht := component hs G hp hc hr.admissible hr.law hr.fixed hr.ordinary hr.registers A₀ hb x l₀
  refine ht.trans ?_
  exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
