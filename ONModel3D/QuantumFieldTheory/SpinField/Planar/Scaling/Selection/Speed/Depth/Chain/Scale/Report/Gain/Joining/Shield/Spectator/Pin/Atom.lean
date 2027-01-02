module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Assemble

/-! Uncompress the whole allowed graph in one step. No extension of the old support or of the passive aperture is used in this equality. -/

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
open Acceleration.Support (Space Fiber Carrier slot toSlot unit tensor send measurable_send)
open Acceleration.Start (relocate measurable_relocate)
open Translation.Reversal
open Translation.Reversal.Monomial (Frozen frozen frozenPrice)
variable {r : ℝ}

open Precision.Visit (dilation dilation_tuned)
variable {m : ℕ} {Y : Finset Site} {u₁ : ℝ}
    (x : Fiber F u₁ (Slot.scale F ℓ).val Y)
local notation "r₀" => Subtype.val (Slot.scale F ℓ)
local notation "x₀" => Subtype.val (Free.rescale x)

theorem atom (hA : 1 ≤ F.protect) (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (ht : (3:ℝ)/8 < 1/2) (hu : u < 1/2) (h : Span F ℓ V N)
    (hz : Shields F (Precision.Chart.Child.inside m u) V x₀)
    (y : Tuple F (r₀*Precision.Chart.Child.inside m u) r₀ V) :
    Visit.test θ o hA ht (shrinkBy (a₀) x₀)
      (Slot.point θ ((tighten h.layout
        (Chart.Child.packed_lt (m := m) ℓ hu).le).assemble (slot ∘ y))) =
      Flow.value F.cost F.period_pos o θ.width (Monomial.join x.val (send (locate V) y)) := by
  have hx : Valid F x₀ := ⟨(Free.rescale x).property.1,(Free.rescale x).property.2.1⟩
  have hp := (fits h hu).far (valid_scale h.period hx) (compressed hz)
  have h₁ := hp.join (slot ∘ y)
  have h₂ := assembled h (Chart.Child.packed_lt (m := m) ℓ hu).le x.val y
  have h₃ := original (dilation_tuned ℓ h.period) (w := Monomial.join x.val (send (locate V) y))
    (by rw [h₂]; exact h₁)
  rw [Visit.test,Slot.pairing_point,F.put_slice]
  exact (hi (0,dilation F ℓ N) _ _ h₃ h₁ (by rw [zero_act,← nodes_scale,h₂]; rfl)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin
end
