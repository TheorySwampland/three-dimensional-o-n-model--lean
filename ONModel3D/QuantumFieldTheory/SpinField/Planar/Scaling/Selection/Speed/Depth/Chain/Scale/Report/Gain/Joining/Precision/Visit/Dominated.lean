module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Rebase

/-! Products of physical probabilities converge against any
fixed integrable test. Only preservation of the one-coordinate
field law is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

open Network Network.Flow Finset
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested)
open Letter.Period.Magnetic.Recovery.Seed (frameAt slot_nodes act_compose)
open Network.Flow.Slot (Mass Local)
open scoped Classical

variable {κ : Type} {F : Frame κ} {q u v : ℝ} {n k : ℕ}
    (L : Layout F u v n) (H : Layout F q u k)
open MeasureTheory Critical Reference
open Letter.Period.Magnetic.Initial.Window (View)
open Letter.Period.Magnetic.Report (Step)
open Letter.Period.Magnetic.Recovery
open Letter.Packet.Field (child)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Stress.Multiple.Expansion.Window (placeTest_comp)
variable {m : ℕ} {A Θ : Type} [Fintype A] [Fintype Θ] {Δ σ : ℝ}
    (S : Step F u Δ σ m A Θ) {K : Channel (width m) A} {μ : FieldLaw 2}
    (hμ : Stress.ConformalLaw μ Δ)
open Letter.Period.Magnetic.Initial (Admissible Represents product_tested)
open Letter.Period.Magnetic.Initial.Window (OnPoints encoded integrate encode_place emit
  stack_plain encoded_stack placed_plain)
open Stress.Multiple.Expansion.Window (Block)
variable (θ : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (R : Mass F v →L[ℝ] ℝ)
    {E : Interaction.Kernel 2} {b : Block}
    {g : Letter.Period.Magnetic.Initial.Layout F u q}
open Letter.Period.Magnetic.Recovery.Seed (separate_eq)
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Letter.Period.Magnetic.Initial (Moments reader_moments)
open Letter.Packet.Sensor (step)
variable {Y : A → Mass F u} {U : Reader A} {Z : Field 2 → ℝ}
    {w : Fin n → Field 2 → Field 2} (hw : ∀ i, View μ Δ (L.scale i) (L.center i) (w i))
    (o : F.Tables) (hv : v < 1/2)
    (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (hR : Respects θ o hA hv R) (hc : Meet.Mixing.Interior K)
    (hk : S.weights.Realizes K S.mark S.r)
local notation "J" => Full.Child m S.r
open Letter.Packet.Sensor (Approaches)
open Filter
open scoped Topology

theorem field_limit {T : ℕ → Reader A} (ha : Approaches μ T U)
    (hZ : Integrable Z μ.toMeasure)
    (hv : ∀ i, MeasurePreserving (w i) μ.toMeasure μ.toMeasure) (a : Fin n → A) :
    Tendsto (fun l => ∫ ω, (∏ i, ((T l).law (w i ω)).mass (a i)) * Z ω ∂μ.toMeasure)
      atTop (𝓝 (∫ ω, (∏ i, (U.law (w i ω)).mass (a i)) * Z ω ∂μ.toMeasure)) := by
  have hh := ae_all_iff.mpr fun i => (hv i).quasiMeasurePreserving.ae ha
  refine tendsto_integral_of_dominated_convergence (fun ω => ‖Z ω‖)
    (fun l => (Finset.measurable_prod univ (fun i _ =>
      ((T l).measurable (a i)).comp (hv i).measurable)).aestronglyMeasurable.mul
        hZ.aestronglyMeasurable) hZ.norm (fun l => .of_forall fun ω => ?_) ?_
  · let p := Law.array (fun i => (T l).law (w i ω))
    change ‖p.mass a * Z ω‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (p.positive a).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (p.le_one _)
  filter_upwards [hh] with ω hω
  exact (tendsto_finsetProd _ fun i _ => hω i (a i)).mul_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
