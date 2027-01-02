module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Integral

/-! Restriction to a subset of rings keeps the ambient antichain, spacing and private letters unchanged. -/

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

def narrow (S : Finset I) (V : I → Type) : (Σ i : ↥S, V i.val) ↪ (Σ i, V i) where
  toFun z := ⟨z.1.val,z.2⟩
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    obtain rfl : i = j := Subtype.ext (Sigma.mk.inj he).1
    exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj he).2)

def Layout.thin (a : Layout A s pos R h u₀ z₀) (S : Finset I) :
    Layout A s (pos ∘ Subtype.val (p := (· ∈ S))) (R ∘ Subtype.val)
      (h ∘ Subtype.val) (u₀ ∘ Subtype.val) (z₀ ∘ Subtype.val) where
  slot := (narrow S (fun i => ↥(shell (u₀ i) (z₀ i)))).trans a.slot
  present i := a.present i.val
  placed i := a.placed i.val
  ample i := a.ample i.val
  round i := a.round i.val
  near i := a.near i.val

theorem Layout.chosen (a : Layout A s pos R h u₀ z₀)
    (hq : Radial.System Q Δ) (S : Finset I) (f : ∀ i, (↥(shell (u₀ i) (z₀ i)) → B) → ℝ)
    (hf : ∀ i, Measurable (a.sample P H i (f i))) :
    mean P (normalizedLaw Q) H A (fun y => ∏ i ∈ S, f i (fun d => y (a.slot ⟨i,d⟩))) =
      ∫ ω, ∏ i ∈ S, a.centered P H Δ i (f i)
        (Letter.Packet.Field.Annulus.move (pos i) ω) ∂(normalizedLaw Q).toMeasure := by
  have hm := (a.thin S).joint (P := P) (H := H) hq (fun i => f i.val) (fun i => hf i.val)
  refine Eq.trans ?_ (hm.trans ?_)
  · exact congrArg (mean P (normalizedLaw Q) H A) (funext fun y =>
      (S.prod_attach (fun i => f i (fun d => y (a.slot ⟨i,d⟩)))).symm)
  exact integral_congr_ae (.of_forall fun ω =>
    S.prod_attach (fun i => a.centered P H Δ i (f i)
      (Letter.Packet.Field.Annulus.move (pos i) ω)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement
end
