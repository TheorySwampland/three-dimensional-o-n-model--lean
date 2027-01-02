module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Ungraded

/-! The displayed value equals the specified grouped magnetic trial against every exterior color component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Critical Network Network.Flow MeasureTheory Finset
open Precision
open Equator.Rigid (normalizedKernel normalizedLaw)
open Network.Eliminate (low)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Good Polynomial channels)
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Letter.Period.Magnetic.Initial.Window (encoded integrate block)
open Network.Flow.Slot (Local Mass price price_pos)
open Recovery.Strong.Magnetic (Window info)
open QFTInfra.Foundation (Point Config)
open Stress.Multiple.Expansion.Window (Block)
open Metric (closedBall)
open Letter.Packet.Sensor (D)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical

variable {κ : Type} {F : Frame κ} {V : Finset Site} {O : Set (Point 2)}
    {k n m ℓ : ℕ} {Δ : ℝ} {f : Window O}
    {g : Letter.Period.Magnetic.Initial.Layout F (3/8) (1/4)}

open Reference (Reader)
open Recovery.Letter (Word)
open Letter.Period.Magnetic.Report (Grading)
open Letter.Period.Magnetic.Initial (Tested)
open Precision.Chart.Child (word display)
open Experiment.Reading (groupedReader)
open Acceleration.Support (slot)
variable {A : Type} [Fintype A] {u : ℝ}
    {T : Reader A} {θ : Wide} {o : F.Tables} {Y : A → Mass F u}
    {Q : FieldLaw 2} {hA : 1 ≤ F.protect} {hu : u < 1/2}
    (hs : (Slot.scale F ℓ).val/2 < 1/2) (G : Grading F m)
    (hp : Span F ℓ V k) (hc : Span.Covers f V Δ k g)
    (hw : Letter.Period.Magnetic.Initial.Admissible F θ Δ)

def field (Δ : ℝ) (m : ℕ) (T : Reader A) (x : ↥V → Word A m) (ω : Field 2) :=
  ∏ z : ↥V, ((groupedReader T Δ m).sensor.read ω z.val).mass (x z)

theorem field_measurable (Δ : ℝ) (m : ℕ) (T : Reader A) (x : ↥V → Word A m) :
    Measurable (field Δ m T x) :=
  Finset.measurable_prod _ fun z _ => (groupedReader T Δ m).sensor.measurable z.val (x z)

theorem field_square (Δ : ℝ) (m : ℕ) (T : Reader A) (x : ↥V → Word A m) (μ : FieldLaw 2) :
    MemLp (field Δ m T x) 2 μ.toMeasure := by
  refine MemLp.of_bound (field_measurable ..).aestronglyMeasurable 1 (.of_forall fun ω => ?_)
  rw [field,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun z _ => by
    let r := (groupedReader T Δ m).sensor.read ω z.val
    exact (Real.norm_of_nonneg (r.positive (x z)).le).trans_le (r.le_one _)

include hc in
theorem shift (hμ : Stress.ConformalLaw (normalizedLaw Q) Δ)
    (T : Reader A) (x : ↥V → Word A m) (c : Fin n → Fin 2) :
    (∫ ω, field Δ m T x (D Δ k ω) * (hc.print c).value ω ∂(normalizedLaw Q).toMeasure) =
      ∫ ω, field Δ m T x ω * Probe.part f.val c ω ∂(normalizedLaw Q).toMeasure := by
  simp_rw [hc.value]
  have he := Letter.Packet.Sensor.preserving hμ k
  let Z := fun ω => field Δ m T x ω * Probe.part f.val c ω
  have hf : Measurable Z := (field_measurable ..).mul
    (Finset.measurable_prod _ fun _ _ => (continuous_eval_const _).measurable)
  exact ((congrArg (fun ρ => ∫ ω, Z ω ∂ρ) he.map_eq.symm).trans
    (integral_map he.measurable.aemeasurable hf.aestronglyMeasurable)).symm

theorem component (hμ : Stress.ConformalLaw (normalizedLaw Q) Δ)
    (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (ho : Probe.Ordinary θ o (normalizedKernel Q) Δ)
    (hr : Registers Δ θ hA hu o (normalizedLaw Q) (normalizedKernel Q) Y T)
    (A₀ : Word A m → Acceleration.Support.Space F ((Slot.scale F ℓ).val/2)
      (Slot.scale F ℓ).val {0})
    (hb : ∀ w, Visit.Same θ o hA hs
      (Acceleration.Support.toSlot (Slot.scale F ℓ).val (A₀ w))
      (Acceleration.Support.toSlot (Slot.scale F ℓ).val (word ℓ G hu hA θ Y w)))
    (x : ↥V → Word A m) (c : Fin n → Fin 2) :
    display ℓ θ hA hs hp.layout (outer hA g.small θ o ((hc.print c).mass g hw))
        (A₀ ∘ x) =
      ∫ ω, field Δ m T x ω * Probe.part f.val c ω ∂(normalizedLaw Q).toMeasure := by
  let p := hc.print c
  let R := outer hA g.small θ o (p.mass g hw)
  have hR := keeps hA g.small θ o g p hw (hc.inside c)
  have hy := hr _ _ g.small R (tested hA g.small θ o _) hR (Letter.Period.Magnetic.Initial.Window.block p)
    (Letter.Period.Magnetic.Initial.Window.compact p)
    (emits hA g.small θ o g p ho hw (hc.inside c))
  let U := fun i => Acceleration.Support.toSlot (Slot.scale F ℓ).val (A₀ (x (V.equivFin.symm i)))
  let W := fun i => Acceleration.Support.toSlot (Slot.scale F ℓ).val
    (word ℓ G hu hA θ Y (x (V.equivFin.symm i)))
  refine (hR.replace hi hp.avoid (X := U) (Y := W) (fun i => hb _)).trans ?_
  exact (joint_read hμ θ hA hu R o g.small hi hR ℓ hs G hp.subset hp.small hp.period hp.border
    hp.avoid hy x).trans (shift hc hμ T x c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
