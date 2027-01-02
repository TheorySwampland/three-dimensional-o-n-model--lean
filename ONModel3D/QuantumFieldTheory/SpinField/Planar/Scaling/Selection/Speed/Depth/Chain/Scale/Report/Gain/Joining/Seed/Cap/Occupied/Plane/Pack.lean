module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Carried
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Pack

import Mathlib.Tactic.Linarith

/-! Register the genuine mixed letter table directly on the spherical grid at any admissible resolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested Separate)
open Letter.Period.Magnetic.Initial.Place (blank stack_mem)
open Letter.Period.Magnetic.Placement (Layout inside_place)
open Mixed (Graph)
open Slot (Mass Local point scale)
open Pressure.Convolution (Carried)
open Finset
open QFTInfra.Foundation (Point)
open Recovery.Layer.Match
open scoped Classical

variable {κ : Type} {F G : Frame κ} {o : F.Tables} {l : Grade.Gain F o}
    {b u : ℝ} {M : Projection.Registration.Model F} {θ : Wide}
    {k n N₀ : ℕ} {V X : Finset Site}

open Acceleration.Support (Space toSlot)
open Precision.Visit (chartLayout dilation_width)
open Recovery.Letter.Bump (mesh)
open Letter.Period.Magnetic.Report (center)

namespace Priced

variable (ℓ : ℕ) (hV : V ⊆ box N₀) (hd : (Recovery.Letter.Bump.mesh N₀).val ≤ (Slot.scale G ℓ).val)
    (hp : ∃ p : ℤ, (Recovery.Letter.Bump.mesh N₀).val = G.period^p)
    (hb : ∀ x : ↥V, ‖Letter.Period.Magnetic.Report.center (m := N₀) ⟨x.val,hV x.property⟩‖ + (Recovery.Letter.Bump.mesh N₀).val / 2 ≤ b)
    (hA : 1 ≤ G.protect) (hs : (Slot.scale G ℓ).val/2 < 1/2)

local notation "r₀" => Subtype.val (Slot.scale G ℓ)
local notation "L₀" => chartLayout ℓ hV hd hp hb

theorem pack_sharp (h : Priced l θ G b M) (hn : 0 < n)
    (hN : 2*(1/(n:ℝ)) + 7/8 * (Recovery.Letter.Bump.mesh N₀).val ≤ M.radius*(1/(n:ℝ))) (Y : ↥V → Space G (r₀/2) r₀ {0})
    (hY : ∀ i : ↥V, i.val ∉ X → toSlot r₀ (Y i) = point θ (blank G (r₀/2))) :
    Carried (M.Valid Atlas.Cell.center (1/(n:ℝ)) (X.image (assign hn N₀)))
      (h.send (1/(n:ℝ)) (Mirror.pack ℓ θ hA hs L₀ Y)) := by
  refine h.carried hn L₀ (fun i => (V.equivFin.symm i).val) (fun i => rfl) ?_ hA hs
    (fun i => toSlot r₀ (Y (V.equivFin.symm i))) (fun a => hY _)
  intro _
  change 2*(1/(n:ℝ)) + 7/4*((Precision.Visit.dilation G ℓ N₀).val*(r₀/2)) ≤ _
  rw [dilation_width]
  linarith only [hN]

theorem pack_valid (h : Priced l θ G b M) (hn : 0 < n)
    (hN : 2*(1/(n:ℝ)) + (Recovery.Letter.Bump.mesh N₀).val ≤ M.radius*(1/(n:ℝ))) (Y : ↥V → Space G (r₀/2) r₀ {0})
    (hY : ∀ i : ↥V, i.val ∉ X → toSlot r₀ (Y i) = point θ (blank G (r₀/2))) :
    Carried (M.Valid Atlas.Cell.center (1/(n:ℝ)) (X.image (assign hn N₀)))
      (h.send (1/(n:ℝ)) (Mirror.pack ℓ θ hA hs L₀ Y)) := by
  exact h.pack_sharp ℓ hV hd hp hb hA hs hn
    ((add_le_add le_rfl (mul_le_of_le_one_left (Recovery.Letter.Bump.mesh N₀).property.le
      (by norm_num : (7:ℝ)/8 ≤ 1))).trans hN) Y hY

end Priced

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
