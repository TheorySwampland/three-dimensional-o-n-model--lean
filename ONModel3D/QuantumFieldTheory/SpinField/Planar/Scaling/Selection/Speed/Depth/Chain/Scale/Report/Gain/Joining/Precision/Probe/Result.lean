module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.External

/-! Recover every exposed word of the original partially priced chart with a single compatible reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe

open MeasureTheory Filter Finset Critical
open Recovery.Strong.Magnetic (Window info)
open Recovery.Strong.Exterior (Cylinder)
open Stress.Shear.Net.Law (inner_toLp integral_mul_eq_zero memLp_exp memLp_power)
open Thermal.Bond (Magnetic probe)
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Classical
variable {U : Set (Point 2)} {μ : FieldLaw 2} (hm : FirstZero.RegularLaw μ)
open Network Network.Flow
open Letter.Period.Magnetic.Initial (Layout Polynomial channels)
open Letter.Period.Magnetic.Report (Grading)
open Letter.Packet.Sensor (D)
open Stress.Multiple.Expansion.Window (placeTest placeTest_support)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Bump (mesh)
open Visit (radius)
variable {κ : Type} {F : Frame κ} {m M N n : ℕ} (d : ℝ)

open Letter.Period.Magnetic.Initial (Tested)
open Letter.Period.Magnetic.Initial.Window (block compact)
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Slot (Mass)
open Recovery.Letter (Word)
open Experiment.Reading (groupedReader)
open Reference (Reader)
open Chart.Child (word Pass display)
open Stress.Multiple.Expansion.Window (Block)
variable {A : Type} [Fintype A]
    {u : ℝ} (θ : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2) (o : F.Tables)
    {K : Interaction.Kernel 2} {Y : A → Mass F u} {T : Reader A} (ℓ : ℕ)
    (hs : (Slot.scale F ℓ).val/2 < 1/2) (G : Grading F m)

open Experiment.Exchange (Locations)
open Equator.Rigid (normalizedLaw)
open Recovery.Smooth.Exterior.Ball (values)
open Translation (Tilt)
open Translation.Placement (install central external)
open Spherical.Atlas (Resolution)
variable [MeasurableSpace A] {τ : ℝ} {Z : Tilt (Word A m)}
    {Q : FieldLaw 2} {s : Resolution} {a : Spacing} {I : Site → Fin (s.count n)}
    {b : Translation.Placement.Outer (normalizedLaw Q) (groupedReader T d m) n M Z.zone}
    (hb : Locations s a d I b)
variable [Nonempty A] [MeasurableSingletonClass A]
    (hc : Stress.ConformalLaw (normalizedLaw Q) d)
    (hr : FirstZero.RegularLaw (normalizedLaw Q))
    (hw : Letter.Period.Magnetic.Initial.Admissible F θ d)
    (ho : Ordinary θ o K d)
    (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (ht : Observes d θ hA hu o (normalizedLaw Q) K Y T) (hm₀ : 0 < m)
open Acceleration.Support (Space)
local notation "r" => Subtype.val (Slot.scale F ℓ)

include hb hc hr hw ho hi ht hm₀ in
theorem result (he : Z.base = (install b).draw (normalizedLaw Q)) (τ : ℝ) :
    ∃ O : ContinuousMultilinearMap ℝ (fun _ : ↥(box M) => Space F (r/2) r {0}) ℝ,
      Pass ℓ θ hA hs o O ∧ ∀ x : ↥(box M) → Word A m,
        O (fun i => word ℓ G hu hA θ Y (x i)) = Chart.exposed Z τ (box M) x := by
  obtain ⟨O,hO,hx⟩ := joint hr d θ hA hu o ℓ hs G hc hw ho hi ht hm₀
    (price_info d hb τ) (price_square _ _ _ _ _)
  refine ⟨O,hO,fun x => (hx x).trans ?_⟩
  rw [Chart.prior he]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only [table]
  rw [Chart.outside_value]
  exact congrArg (· * Chart.external (install b) Z τ (box M) ω)
    (prod_congr rfl fun z _ => by rw [central b z.property])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe
end
