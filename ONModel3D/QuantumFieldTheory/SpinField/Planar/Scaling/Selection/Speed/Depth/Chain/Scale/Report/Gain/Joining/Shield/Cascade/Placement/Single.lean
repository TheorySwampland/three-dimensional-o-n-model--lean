module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Integral

/-! A single ring can be charged using only its own letters. The base integral is exactly the marginal of the full observation. -/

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

variable [Nonempty B]
    {P : Reference.Sensor Φ B} {W₀ : Reader (Word B m)}
    {H : Word B m → Law B} {n i : ℕ}
open Equator.Rigid (normalizedLaw)
open Thermal.Bond.Single (preserves)
open Letter.Packet.Field
open Letter.Packet.Field.Plane (scales)
open Letter.Packet.Field.Annulus (move_zero move_add move_integral)
open Physical.Stationary (mean)

variable {Q : FieldLaw 2} (a₁ : Layout A s pos R h u₀ z₀)

def Layout.entry (a : Layout A s pos R h u₀ z₀) (i : I) :
    ↥(shell (u₀ i) (z₀ i)) ↪ ↥(a.only i) where
  toFun w := ⟨(a.slot ⟨i,w⟩).val,mem_image.mpr ⟨w,mem_univ _,rfl⟩⟩
  inj' := by
    intro w v he
    have hq : (a.slot ⟨i,w⟩).val = (a.slot ⟨i,v⟩).val :=
      congrArg (fun u : ↥(a.only i) => u.val) he
    exact eq_of_heq (Sigma.mk.inj (a.slot.injective (Subtype.ext hq))).2

theorem Layout.inside (a : Layout A s pos R h u₀ z₀) (hi : Stationary.Interior A n)
    (i : I) : Stationary.Interior (a.only i) n := by
  intro z hz
  obtain ⟨v,hv,he⟩ := (TreeLaw.live_iff _ _).mp hz
  exact hi z ((TreeLaw.live_iff _ _).mpr ⟨v,a.only_le i hv,he⟩)

set_option maxHeartbeats 1200000 in
theorem Layout.single (a : Layout A s pos R h u₀ z₀)
    (hq : Radial.System Q Δ) (i : I) (f : (↥(shell (u₀ i) (z₀ i)) → B) → ℝ)
    (hf : Measurable (a.sample P H i f)) :
    (∫ ω, a.centered P H Δ i f ω ∂(normalizedLaw Q).toMeasure) =
      mean P (normalizedLaw Q) H (a.only i) (fun y => f (fun w => y (a.entry i w))) := by
  rw [a.integral hq i f hf]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  exact (single_mean (signals P L H A ω) a.slot i f).trans
    ((Precision.restrict_array (signals P L H (a.only i) ω) (a.entry i)).mean f).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement
end
