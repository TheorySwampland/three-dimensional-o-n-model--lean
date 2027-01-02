module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Inside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Scale

/-! The packed chart translates each private state once and then applies the prescribed common dilation to the entire physical graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin

open MeasureTheory Network Network.Flow Critical Finset
open QFTInfra.Foundation (Point Config)
open Reference (Reader)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Recovery.Letter.Restart (wide)
open Scaling.Selection.Letter.Period.Magnetic.Placement (Layout shift)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Valid Invariant act)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Window (encoded)
open Mark.Tree (nodes nodes_join nodes_scale mem_nodes)
open Slot (Mass Local shrinkBy)
open Placed (Avoid ApartFrom Span Far)
open Precision
open scoped Classical
variable {κ : Type} {F : Frame κ} {u v s : ℝ} {ℓ N n : ℕ}
    {V : Finset Site} {L : Layout F u v n} {z w : Flow.Family}
    {θ : Wide} {o : F.Tables}
local notation "a₀" => Recovery.Letter.Bump.mesh N

open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Letter.Period.Magnetic.Placement (stack translate translate_price)
open Letter.Period.Magnetic.Recovery.Seed (shrink_stack)
open Acceleration.Support (Space Fiber Carrier slot toSlot unit tensor send measurable_send)
open Acceleration.Start (relocate measurable_relocate)
open Translation.Reversal
open Translation.Reversal.Monomial (Frozen frozen frozenPrice)
variable {r : ℝ}

open Precision.Visit (dilation dilation_mul inverse)
open Letter.Period.Magnetic.Placement (place)

theorem shrink_translate (a : Spacing) (x : Point 2) (w : Flow.Family) :
    shrinkBy a (translate x w) = place (a.val • x) a w := by
  refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
  change (Letter.Period.Magnetic.Placement.shift x (w.2 j)).scale a = Letter.Period.Magnetic.Placement.shift (a.val • x) ((w.2 j).scale a)
  cases w.2 j <;> simp [Letter.Period.Magnetic.Placement.shift,Item.scale,smul_add]

theorem unscale (a : Spacing) (w : Flow.Family) :
    shrinkBy (inverse a) (shrinkBy a w) = w := by
  have h : inverse a * a = Frame.unit.2 := Subtype.ext (inv_mul_cancel₀ a.property.ne')
  rw [Mark.scale_scale,h,Visit.unit_shrink]

theorem original {a : Spacing} (ha : ∃ j : ℤ, a.val = F.period ^ j)
    (h : Valid F (shrinkBy a w)) : Valid F w := by
  obtain ⟨j,hj⟩ := ha
  have he : (inverse a).val = F.period ^ (-j) := by
    rw [zpow_neg,← hj]; rfl
  have hw := valid_scale ⟨-j,he⟩ h
  rwa [unscale] at hw

theorem assembled (hs : Span F ℓ V N) (hv : v ≤ (Slot.scale F ℓ).val/2)
    (w : Flow.Family) (y : Tuple F v (Slot.scale F ℓ).val V) :
    shrinkBy (dilation F ℓ N) (Monomial.join w (send (locate V) y)) =
      Flow.join (shrinkBy (a₀) (shrinkBy (Free.stretch F ℓ) w))
        ((tighten hs.layout hv).assemble (slot ∘ y)).val := by
  have he : (a₀) * Free.stretch F ℓ = dilation F ℓ N :=
    Subtype.ext (div_eq_mul_inv _ _).symm
  rw [Monomial.join,Mark.scale_join,Mark.scale_scale,he,shrink_stack]
  refine congrArg (Flow.join _) (congrArg stack (funext fun i => ?_))
  let x := embed (V.equivFin.symm i).val
  change shrinkBy (dilation F ℓ N) (translate ((Slot.scale F ℓ).val • x) (y i).val) = _
  rw [shrink_translate,smul_smul,dilation_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin
end
