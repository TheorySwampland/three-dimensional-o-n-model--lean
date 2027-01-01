module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.OuterSupport

/-! The real prices of every outer chart use compact magnetic coordinates separated from the observed box. -/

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

include hb in
theorem price_info (τ : ℝ) :
    Measurable[info (outside M)] (Chart.external (install b) Z τ (box M)) := by
  let : MeasurableSpace (Field 2) := info (outside M)
  refine Finset.measurable_prod _ fun z hz => ?_
  obtain ⟨h₀,h₁⟩ := mem_sdiff.mp hz
  have hm : Measurable (values (b z h₀ h₁).image) :=
    Measurable.of_eval fun j => Recovery.Strong.Magnetic.evaluate
      ((hb.cap z h₀ h₁).1 j) (hb.support h₀ h₁ j)
  simp only [external b h₀ h₁]
  exact Finset.measurable_sum _ fun x _ =>
    (((b z h₀ h₁).decoder.measurable x).comp hm).mul measurable_const

theorem price_square (μ : FieldLaw 2) (P : Reference.Sensor (Field 2) (Word A m))
    (Z : Tilt (Word A m)) (τ : ℝ) (M : ℕ) :
    MemLp (Chart.external P Z τ (box M)) 2 μ.toMeasure := by
  refine MemLp.of_bound (Visit.measurable_external P Z τ (box M)).aestronglyMeasurable
    (∏ z ∈ Z.zone \ box M, ∑ x, ‖Chart.price Z τ z x‖) (.of_forall fun ω => ?_)
  rw [Chart.external,norm_prod]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun z _ => ?_
  let r := P.read ω z
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [norm_mul,Real.norm_of_nonneg (r.positive x).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (r.le_one _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe
end
