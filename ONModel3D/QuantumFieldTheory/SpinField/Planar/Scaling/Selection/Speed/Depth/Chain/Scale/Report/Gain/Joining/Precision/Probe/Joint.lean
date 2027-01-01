module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Component

/-! Recover all original exterior weights with a common graph measurement on the selected full box. -/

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
variable (hc : Stress.ConformalLaw μ d)
    (hw : Letter.Period.Magnetic.Initial.Admissible F θ d)
    (ho : Ordinary θ o K d)
    (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (ht : Observes d θ hA hu o μ K Y T) (hm₀ : 0 < m)


include hm hc hw ho hi ht hm₀

theorem joint {Z : Field 2 → ℝ} (hZ : Measurable[info (outside M)] Z)
    (hz : MemLp Z 2 μ.toMeasure) :
    moment μ (table d m M T) Z ∈ (image ℓ θ hA hs o
  (fun (x : ↥(box M) → Word A m) (i : ↥(box M)) => word ℓ G hu hA θ Y (x i))) := by
  refine recover hm (square d μ m M T) (image ℓ θ hA hs o
  (fun (x : ↥(box M) → Word A m) (i : ↥(box M)) => word ℓ G hu hA θ Y (x i))) ?_ hZ hz
  intro f n
  exact powers hm (square d μ m M T) (image ℓ θ hA hs o
  (fun (x : ↥(box M) → Word A m) (i : ↥(box M)) => word ℓ G hu hA θ Y (x i))) f.val n
    (component d θ hA hu o ℓ hs G hc hw ho hi ht hm₀ f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe
end
