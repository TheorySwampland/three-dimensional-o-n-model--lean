module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Move

/-! Align the same original station addresses on any two admissible lattices by their exact mesh ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror

open Network Network.Flow Finset
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial.Place (Invariant act compose)
open Letter.Period.Magnetic.Recovery.Seed (frameAt slot_nodes act_compose product_normal separate_eq)
open Slot (Mass Local)
open Mark.Tree (nodes)
open Precision.Visit (chartLayout dilation_width dilation)
open Recovery.Layer.Match
open Critical (Spacing)
open scoped Classical

variable {κ : Type} {F : Frame κ} {o : F.Tables}
    {n m ℓ N H : ℕ} {V : Finset Site} {b d u : ℝ}
    {θ : Wide} {hA : 1 ≤ F.protect} {hu : u < 1/2}
    {L : Layout F u b n} {T : Layout F u d n}

variable (ℓ : ℕ) (hV : V ⊆ box N) (hW : V ⊆ box H)
    (h₁ : (Recovery.Letter.Bump.mesh N).val ≤ (Slot.scale F ℓ).val)
    (h₂ : (Recovery.Letter.Bump.mesh H).val ≤ (Slot.scale F ℓ).val)
    (hp : ∃ p : ℤ, (Recovery.Letter.Bump.mesh N).val = F.period^p)
    (hq : ∃ p : ℤ, (Recovery.Letter.Bump.mesh H).val = F.period^p)
    (hx : ∀ x : ↥V, ‖Report.center (m := N) ⟨x.val,hV x.property⟩‖ +
      (Recovery.Letter.Bump.mesh N).val/2 ≤ b)
    (hy : ∀ x : ↥V, ‖Report.center (m := H) ⟨x.val,hW x.property⟩‖ +
      (Recovery.Letter.Bump.mesh H).val/2 ≤ d)

local notation "L₀" => chartLayout ℓ hV h₁ hp hx
local notation "T₀" => chartLayout ℓ hW h₂ hq hy

def rescale (N H : ℕ) : Sphere :=
  (0,⟨(Recovery.Letter.Bump.mesh H).val/(Recovery.Letter.Bump.mesh N).val,
    div_pos (Recovery.Letter.Bump.mesh H).property (Recovery.Letter.Bump.mesh N).property⟩)

theorem rescale_step (N H : ℕ) :
    (rescale N H).2.val * (Recovery.Letter.Bump.mesh N).val = (Recovery.Letter.Bump.mesh H).val :=
  div_mul_cancel₀ _ (Recovery.Letter.Bump.mesh N).property.ne'

theorem match_frame (i : Fin V.card) :
    compose (rescale N H) (frameAt L₀ i) = frameAt T₀ i := by
  let x := Stress.Fixed.Construction.Mesh.Root.embed (V.equivFin.symm i).val
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change 0 + (rescale N H).2.val • ((Recovery.Letter.Bump.mesh N).val • x) =
      (Recovery.Letter.Bump.mesh H).val • x
    rw [zero_add,smul_smul,rescale_step]
  change (rescale N H).2.val * ((Recovery.Letter.Bump.mesh N).val/(Slot.scale F ℓ).val) =
    (Recovery.Letter.Bump.mesh H).val/(Slot.scale F ℓ).val
  rw [← mul_div_assoc,rescale_step]

open Precision.Chart.Child (display)
open Acceleration.Support (toSlot)

theorem same_display (hA : 1 ≤ F.protect) (hs : (Slot.scale F ℓ).val/2 < 1/2)
    (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width)) (hb : b < 1/2) (hd : d < 1/2) :
    display ℓ θ hA hs L₀ (Cylinder.read hA hb θ o (F.slice o θ.width)) =
      display ℓ θ hA hs T₀ (Cylinder.read hA hd θ o (F.slice o θ.width)) := by
  refine ContinuousMultilinearMap.ext fun x => ?_
  exact move_layout (hA := hA) (hu := hs) hi hb hd (rescale N H)
    (match_frame ℓ hV hW h₁ h₂ hp hq hx hy)
    (fun i => toSlot (Slot.scale F ℓ).val (x (V.equivFin.symm i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror
end
