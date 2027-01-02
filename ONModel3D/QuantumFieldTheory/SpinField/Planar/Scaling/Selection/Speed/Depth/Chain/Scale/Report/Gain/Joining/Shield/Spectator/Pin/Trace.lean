module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Magnify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Joint

/-! Evaluate all pointwise amplitudes at the physical scale and then return the passive sensor to the compressed chart by its own dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin

open MeasureTheory Network Network.Flow Critical Finset
open QFTInfra.Foundation (Point Config)
open Reference (Reader)
open Slot (Mass)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open Scaling.Selection.Letter.Period.Magnetic.Initial.Window
open Stress.Multiple.Expansion.Window (Block placeTest_support)
open Precision.Visit (vacant vacant_value vacant_compact vacant_integral)
open scoped Classical
variable {κ A : Type} [Fintype A] {F : Frame κ} {u q d : ℝ} {g : Layout F u q}
    {θ : Wide} {n : ℕ} {μ : FieldLaw 2} {O : Set (Point 2)} {Z : Field 2 → ℝ}
    {r : Fin n → Spacing} {z : Fin n → Point 2}
    {H : Mobius.Table → ℝ} {f : (Fin n → Mass F u) → ℝ}
    {Y : A → Mass F u} {T : Reader A}
open Precision.Visit (magnify inverse magnify_preserving)
open Stress
open Stress.Multiple.Expansion.Window (placeTest placeTest_comp placeTest_apply)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter.Restart (wide)
open Letter.Packet.Sensor (D preserving)
variable {N : ℕ} (hμ : Stress.ConformalLaw μ d)

include hμ in
theorem trace (hr : Reading μ O H Z) (hw : Letter.Period.Magnetic.Initial.Admissible F θ d)
    (hy : Represents g θ d Y T) (hm : FirstZero.RegularLaw μ)
    (hf : Separate f) (h : OnPoints g θ d (fun i => wide N * r i)
      (fun i => (wide N).val • z i) vacant H f)
    (hO : ∀ i, ∀ y : Point 2, ‖y‖ ≤ q →
      (wide N * r i).val • y + (wide N).val • z i ∈ O)
    {w : Fin n → Field 2 → Field 2} (hv : ∀ i, View μ d (r i) (z i) (w i))
    (a : Fin n → A) :
    f (fun i => Y (a i)) =
      ∫ ω, (∏ i, (T.law (w i ω)).mass (a i)) * Z (D d N ω) ∂μ.toMeasure := by
  rw [magnetic hr hw hy hm hf h hO (fun i => view hμ (hv i) (wide N)) a]
  let t := fun ω => (∏ i, (T.law (w i (magnify d (wide N) ω))).mass (a i)) * Z ω
  have ht : Measurable t := Measurable.mul (Finset.measurable_prod _ fun i _ =>
    (T.measurable _).comp ((view hμ (hv i) (wide N)).preserves.measurable)) hr.measurable
  have he := integral_map (preserving hμ N).measurable.aemeasurable
    (ht.stronglyMeasurable.aestronglyMeasurable (μ := Measure.map (D d N) μ.toMeasure))
  rw [(preserving hμ N).map_eq] at he
  simpa only [t,Function.comp_apply,restore] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin
end
