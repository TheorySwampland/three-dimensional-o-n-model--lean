module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Fraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Chart

/-! Record the required simultaneous measurements and the actual bounded observations on one fixed box. -/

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

def Observes (μ : FieldLaw 2) (K : Interaction.Kernel 2) (Y : A → Mass F u) (T : Reader A) :=
  ∀ (v : ℝ) (hv : v < 1/2) (R : Mass F v →L[ℝ] ℝ),
    Tested R → Visit.Respects θ o hA hv R → ∀ b : Block, b.compact →
      Visit.Emits θ R d K b → Visit.Measures θ hA hu R d μ Y T b.value

def table (m M : ℕ) (T : Reader A) (x : ↥(box M) → Word A m) (ω : Field 2) :=
  ∏ z : ↥(box M), ((groupedReader T d m).sensor.read ω z.val).mass (x z)

theorem square (μ : FieldLaw 2) (m M : ℕ) (T : Reader A) (x : ↥(box M) → Word A m) :
    MemLp (table d m M T x) 2 μ.toMeasure := by
  have hm : Measurable (table d m M T x) := Finset.measurable_prod _ fun z _ =>
    (groupedReader T d m).sensor.measurable z.val (x z)
  refine MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall fun ω => ?_)
  rw [table,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun z _ => by
    let r := (groupedReader T d m).sensor.read ω z.val
    exact (Real.norm_of_nonneg (r.positive (x z)).le).trans_le (r.le_one _)

theorem moment_D (hc : Stress.ConformalLaw μ d) {Z : Field 2 → ℝ} (hz : Measurable Z)
    (N : ℕ) (m M : ℕ) (T : Reader A) (x : ↥(box M) → Word A m) :
    moment μ (table d m M T) Z x =
      ∫ ω, table d m M T x (D d N ω) * Z (D d N ω) ∂μ.toMeasure := by
  have he := Letter.Packet.Sensor.preserving hc N
  let f := fun ω => table d m M T x ω * Z ω
  have hf : Measurable f := (Finset.measurable_prod _
    (fun z _ => (groupedReader T d m).sensor.measurable z.val (x z))).mul hz
  exact (congrArg (fun ρ => ∫ ω, f ω ∂ρ) he.map_eq.symm).trans
    (integral_map he.measurable.aemeasurable hf.aestronglyMeasurable)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe
end
