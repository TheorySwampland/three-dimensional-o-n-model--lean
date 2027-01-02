module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Reduction

/-! The display draws the same physical tuple scaled by the reporting mesh. The source price does not take a second dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Critical Network Network.Flow MeasureTheory Finset
open Acceleration.Support (Fiber Carrier slot measurable_slot Space toSlot tuple_post)
open Scaling.Selection.Letter.Period.Magnetic.Placement (Layout stack)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Network.Flow.Slot (Mass Local price price_pos)
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Precision
open Precision.Chart.Child (display)
open scoped Classical

variable {κ : Type} {F : Frame κ} {V : Finset Site} {ℓ : ℕ} {u r v : ℝ}
    {O : Set (Point 2)} {A : Type}

open Letter.Period.Magnetic.Placement (shift)
open Letter.Period.Magnetic.Recovery.Seed (shrink_stack)
open Precision.Visit (dilation dilation_mul)
open Recovery.Letter.Bump (mesh)
variable {k : ℕ}

theorem place_scale (t : Spacing) (r : ℝ) (z : Point 2) (x : Item) :
    (Letter.Period.Magnetic.Placement.shift (r • z) (x.scale ⟨1,one_pos⟩)).scale t =
      Letter.Period.Magnetic.Placement.shift ((t.val * r) • z) (x.scale t) := by
  rw [Flow.scale_one]
  cases x <;> simp only [Letter.Period.Magnetic.Placement.shift,Item.scale,Sum.map_inl,Sum.map_inr,smul_add,smul_smul]

theorem Span.scaled (h : Span F ℓ V k) (w : Input F (Slot.scale F ℓ).val V) :
    (h.layout.assemble (Acceleration.Support.slot ∘ w)).val =
      Slot.shrinkBy (Recovery.Letter.Bump.mesh k) (unitFamily F ℓ V w) := by
  have he : (Recovery.Letter.Bump.mesh k) * Free.stretch F ℓ = dilation F ℓ k :=
    Subtype.ext (div_eq_mul_inv _ _).symm
  rw [unitFamily,Mark.scale_scale,he]
  change stack _ = Slot.shrinkBy _ (stack _)
  rw [shrink_stack]
  refine congrArg stack (funext fun i => ?_)
  let z := embed (V.equivFin.symm i).val
  have hh (x : Item) := place_scale (dilation F ℓ k) (Slot.scale F ℓ).val z x
  simp only [dilation_mul] at hh
  exact Sigma.ext rfl (heq_of_eq (funext fun a => (hh ((w i).val.2 a)).symm))

theorem Span.count (h : Span F ℓ V k) (w : Input F (Slot.scale F ℓ).val V) :
    Flow.count (h.layout.assemble (Acceleration.Support.slot ∘ w)).val.2 =
      Flow.count (family F (Slot.scale F ℓ).property V w).2 := by
  rw [h.scaled]
  exact (count_scale _ _).trans (unit_count F ℓ V w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
