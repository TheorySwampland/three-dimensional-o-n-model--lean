module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Rescale

/-! Keep the microscopic estimate together with the chosen exponent. Read arbitrary letters at unit-spaced physical locations with the charged underlying graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Network Finset
open Equator.Rigid (normalizedKernel normalizedLaw axialUnit Measured)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid endpoints marks Drawing)
open Mobius (Table Ball)
open Mobius.Table (Clean Moved Mesh Priced Kit tree kids extent Converges sample)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {hν : IsFreeBoundaryState betaChi ν} {A B Δ D H q : ℝ} {s : Shape} {x : Data s}
    {κ : Type} [Fintype κ] {k : Kit κ} {O : Set (Point 2)}

open Recovery.Strong.Exterior (Cylinder)
open Recovery.Strong.Magnetic (info local_lattice)
open Zoom (Guard response project views CylinderBound bounded_project)
variable {m : Mesh ν S p Q 1} {Y : Field 2 → ℝ} {μ : FieldLaw 2}
    {T : Table} {v : Field 2 → ℝ} {U : Set (Point 2)} {M N : ℝ}

open Acceleration.Support (Fiber)
open Mobius.Table (diagram Sound)
variable {u r : ℝ} {V : Finset Site} {Φ : Flow.Frame κ} {w : Fiber Φ u r V}


open Zoom (signedMass bareCost Watches Signed raw)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open Frontier.Letter.Pairing (complexity)
open UniqueCFT.Report (Law)
variable {α c : ℝ} {I : Finset Site} {Z : Type} [Fintype Z]
    {P : Reference.Sensor (Field 2) Z} {f : (↥I → Z) → ℝ}

attribute [local instance 2000] Frontier.Letter.Physical.indexDecidable
  Frontier.Letter.Physical.stopDecidable

open Equator.Rigid (Growth)
open Network.Eliminate (low)
variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {l d : ℝ}
    [FiniteDimensional ℝ (low Q Δ l)] {η : Flow.Wide}
    {X : Calibration.High.Supply κ Q Δ l d u η}

structure Certificate (hν : IsFreeBoundaryState betaChi ν) (m : Mesh ν S p Q 1)
    (X : Calibration.High.Supply κ Q Δ l d u η) (D H q c : ℝ) : Prop where
  raw : IsRawField S
  probe : p ≠ 0
  estimate : Estimate hν S p Q Δ X.k X.F.protect X.F.ratio.val D H q
  rate : Rate X.F X.m.a c D H q
  tends : Tendsto (fun n => law ν S (axialUnit hν) (m.spacing n)) atTop (𝓝 (normalizedLaw Q))

theorem Prepared.certificate (h : Prepared hν S p X)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) :
    ∃ c > (0:ℝ), ∃ D H q, ∃ m : Mesh ν S p Q 1, Certificate hν m X D H q c := by
  obtain ⟨D,H,q,hD,hpaid,hH,hq,hprice,he⟩ := h
  let c := max 1 (max D (X.m.a * H))
  have hc : 0 < c := one_pos.trans_le (le_max_left _ _)
  have hm : max D (X.m.a * H) ≤ Real.exp c := by
    refine (le_max_right 1 _).trans (le_trans ?_ (Real.add_one_le_exp c))
    exact le_add_of_nonneg_right zero_le_one
  have hh : Rate X.F X.m.a c D H q :=
    ⟨X.m.positive,hc.le,(le_max_left _ _).trans hm,(le_max_right _ _).trans hm,hq,
      zero_le_one.trans hD,hpaid,hprice,zero_le_one.trans hH⟩
  obtain ⟨m⟩ := Mesh.exists hQ zero_le_one
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have ht := Equator.Rigid.axialUnit_limit hν hS hp m.vanishing m.law (hg.unit hν hS hp hQ)
  exact ⟨c,hc,D,H,q,m,hS,hp,he,hh,ht.1⟩

variable {ℓ : ℕ} {u₀ : ℝ} (h : Certificate hν m X D H q c)

def Measures (hν : IsFreeBoundaryState betaChi ν) (m : Mesh ν S p Q 1)
    (X : Calibration.High.Supply κ Q Δ l d u η) (D H q : ℝ) (O : Set (Point 2))
    (ℓ : ℕ) (w : Flow.Family) (v : Field 2 → ℝ) : Prop :=
  MeasuredAt hν m Δ X.k X.F.ratio.val D H q O (data (Flow.Slot.shrinkBy (stretch X.F ℓ) w)) v

include h in
set_option maxHeartbeats 900000 in
theorem Certificate.measure [Nonempty Z] (ho : Watches P I O) (ℓ : ℕ) (u₀ : ℝ) (V : Finset Site) :
    ∃ f : Fiber X.F u₀ (Flow.Slot.scale X.F ℓ).val V → (↥I → Z) → ℝ, (∀ i, Measurable fun w => f w i) ∧
      (∀ w, ∑ i, |f w i| ≤ bareCost X.F w.val) ∧
      (∀ w, ∃ v, Measurable v ∧ (∀ ω, |v ω| ≤ Real.exp (c * complexity w.val)) ∧
        ∀ i, f w i = signedMass P (normalizedLaw Q) I v i) ∧
      (∀ w, w.val = empty → ∀ i, f w i = signedMass P (normalizedLaw Q) I 1 i) ∧
      ∀ w, (∑ i, f w i) = Flow.value X.F.cost X.F.period_pos X.o η.width w.val ∧
        ∃ v, Measures hν m X D H q O ℓ w.val v ∧ ∀ i,
          f w i = X.m.a ^ Flow.count w.val.2 * signedMass P (normalizedLaw Q) I v i := by
  obtain ⟨f,hf,hr⟩ := readings (Φ := X.F) X.valid.sound h.estimate h.raw h.probe m
    h.tends ho X.m.a ((stretch X.F ℓ).val * u₀) 1 V
  have hQ : Q ∈ clusterLaws ν S p := ⟨_,m.vanishing,m.law⟩
  refine ⟨fun w => f (rescale w),fun i => (hf i).comp (rescale_measurable X.F ℓ u₀ V),
    fun w => ?_,fun w => ?_,fun w hw => (hr _).origin (rescale_empty w hw)
      (Table.value_one hν h.raw h.probe hQ),fun w => ⟨?_,?_⟩⟩
  · have hh := (hr (rescale w)).high h.rate ho
    rw [bareCost,rescale_count] at hh
    exact hh
  · have hl := (hr (rescale w)).low h.rate
    simp only [complexity,rescale_count] at hl
    exact hl
  · have hplot : Flow.plot (normalizedKernel Q) Δ X.k X.F.ratio.val (rescale w).val =
        Flow.plot (normalizedKernel Q) Δ X.k X.F.ratio.val w.val :=
      Flow.plot_scale X.valid.sound (stretch X.F ℓ) (w := w.val) w.property.1
    rw [(hr _).total,rescale_count,hplot,X.stable η,Calibration.High.weight,
      Flow.reference_eq w.property.1]
  obtain ⟨v,hv,he⟩ := hr (rescale w)
  rw [rescale_count] at he
  exact ⟨v,hv,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
