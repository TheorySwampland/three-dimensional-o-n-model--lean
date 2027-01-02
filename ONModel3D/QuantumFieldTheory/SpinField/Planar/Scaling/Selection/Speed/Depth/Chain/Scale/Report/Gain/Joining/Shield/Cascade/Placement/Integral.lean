module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Average

/-! Pass both the individual shell expectations and the joint product to the translated field. The dilation acts once on the joint expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement

open Critical MeasureTheory
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Reference (Reader)
open Shield.Lattice (axis_dist axis_mul)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (child)
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open scoped Classical

local notation "Φ" => Field 2

variable {a r Δ : ℝ} {x : Point 2} {z j : Site} {m u : ℕ}
    {B : Type} [Fintype B] {W : Reader B}
open Frontier.Letter.Physical
open TreeLaw (fixedRows signals first live)
open Experiment.Reading (regroup)
open Thermal.Bond.Single (field)
open Recovery.Strong.Magnetic (info_mono)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Finset

attribute [local instance 2000] indexDecidable stopDecidable

variable {L : Experiment.Layout m} {A : Finset L.Index}
    {I : Type} {s : Spacing} {pos : I → Point 2} {R : I → Spacing}
    {h u₀ : I → ℕ} {z₀ : I → Site}
open Frontier.Letter
open Experiment.Reading (groupedReader)

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {P : Reference.Sensor Φ B} {W₀ : Reader (Word B m)}
    {H : Word B m → Law B} {n i : ℕ}
open Equator.Rigid (normalizedLaw)
open Thermal.Bond.Single (preserves)
open Letter.Packet.Field
open Letter.Packet.Field.Plane (scales)
open Letter.Packet.Field.Annulus (move_zero move_add move_integral)
open Physical.Stationary (mean)

variable {Q : FieldLaw 2} (a₁ : Layout A s pos R h u₀ z₀)

set_option maxHeartbeats 1200000

theorem Layout.sample_measurable (a : Layout A s pos R h u₀ z₀)
    {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Carrier.Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Carrier.Balance.Book (Word B m) U}
    (t : Carrier.Balance.Track B ρ J b G) (hl : L.Separate)
    (P : Reference.Sensor Φ B) (i : I) (f : (↥(shell (u₀ i) (z₀ i)) → B) → ℝ) :
    Measurable (a.sample P ρ.kernel i f) := by
  unfold sample Law.mean
  refine measurable_fun_sum _ fun y _ => Measurable.mul ?_ measurable_const
  exact measurable_fun_prod _ fun w _ =>
    TreeLaw.signal_measurable P L hl t (a.slot ⟨i,w⟩).val (y w)

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem Layout.integral (a : Layout A s pos R h u₀ z₀)
    (hq : Radial.System Q Δ) (i : I) (f : (↥(shell (u₀ i) (z₀ i)) → B) → ℝ)
    (hf : Measurable (a.sample P H i f)) :
    (∫ ω, a.centered P H Δ i f ω ∂(normalizedLaw Q).toMeasure) =
      mean P (normalizedLaw Q) H A (fun y => f (fun d => y (a.slot ⟨i,d⟩))) := by
  have hm := hq.normalized
  have hv := preserves (scales hq) s
  have he := integral_map hv.measurable.aemeasurable (hf.aestronglyMeasurable
    (μ := (normalizedLaw Q).toMeasure.map (field Δ s)))
  rw [hv.map_eq] at he
  refine (move_integral hm (-(pos i)) (fun ω => a.sample P H i f (field Δ s ω))).trans
    (he.symm.trans ?_)
  exact integral_congr_ae (.of_forall fun ω =>
    (single_mean (signals P L H A ω) a.slot i f).symm)

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem Layout.joint [Fintype I] (a : Layout A s pos R h u₀ z₀)
    (hq : Radial.System Q Δ) (f : ∀ i, (↥(shell (u₀ i) (z₀ i)) → B) → ℝ)
    (hf : ∀ i, Measurable (a.sample P H i (f i))) :
    mean P (normalizedLaw Q) H A (fun y => ∏ i, f i (fun d => y (a.slot ⟨i,d⟩))) =
      ∫ ω, ∏ i, a.centered P H Δ i (f i) (Letter.Packet.Field.Annulus.move (pos i) ω) ∂(normalizedLaw Q).toMeasure := by
  have hv := preserves (scales hq) s
  have hm : Measurable fun ω => ∏ i, a.sample P H i (f i) ω :=
    measurable_fun_prod _ fun i _ => hf i
  have he := integral_map hv.measurable.aemeasurable (hm.aestronglyMeasurable
    (μ := (normalizedLaw Q).toMeasure.map (field Δ s)))
  rw [hv.map_eq] at he
  refine Eq.trans ?_ (he.trans ?_)
  · exact integral_congr_ae (.of_forall fun ω => group_mean (signals P L H A ω) a.slot f)
  simp only [centered,move_add,neg_add_cancel,move_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement
end
