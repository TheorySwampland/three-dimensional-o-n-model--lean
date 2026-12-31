module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Natural

/-! A parent translation may be absorbed in the center
of an isolated site or in the support of a raw input. The
same affine identity treats both cases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Network.Flow.Slot (price price_pos Mass Local ValidLocal)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y : Finset Site} {n : ℕ}
open Letter.Period.Magnetic.Placement (translate translate_price center_shift last_shift
  first_shift hole_shift measurable_translate stack empty)
open Critical (Spacing)
variable {z : Site}

variable {P P' : Fin n → Finset Site} {Y' : Finset Site}
namespace Layout

variable (L : Layout F u v r s P Y) (R : Layout F u v r s P' Y')
    (k : Fin n → Site)

structure Aligned (L : Layout F u v r s P Y) (R : Layout F u v r s P' Y')
    (k : Fin n → Site) (z : Site) : Prop where
  target : Register.shift z Y = Y'
  source : ∀ i, Register.shift (k i) (P i) = P' i
  scale : ∀ i, R.scale i = L.scale i
  center : ∀ i, (L.scale i).val • (r • embed (k i)) + R.center i = L.center i + s • embed z

variable (h : Aligned L R k z) (w : ∀ i, Fiber F u r (P i))

theorem family_slide :
    R.family (send (fun i => slide (h.source i)) w) = fun i => translate (s • embed z) (L.family w i) := by
  funext i
  rw [family,family,h.scale]
  exact place_slide _ _ _ _ _ (h.center i) (w i).val

theorem assemble_slide :
    R.assemble (send (fun i => slide (h.source i)) w) = slide h.target (L.assemble w) := by
  apply Subtype.ext
  change stack (R.family _) = translate _ (stack (L.family w))
  rw [family_slide L R k h,translate_stack]

theorem ratio_slide (η : ℝ) :
    R.ratio (send (fun i => slide (h.source i)) w) η = L.ratio w η := by
  rw [ratio,ratio,assemble_slide L R k h]
  refine congrArg₂ (· / ·) (translate_price _ _ _ _) ?_
  exact Finset.prod_congr rfl fun i _ => translate_price _ _ _ _

end Layout


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support
end
