module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.Cancel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Annulus

/-! Match the physical shell to a full report by adjoining the independent center labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent

open Critical Reference Finset WordJet
open Recovery.Layer.Band.Tree (combine extent power extra extract)
open Recovery.Letter (Word)
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Meet.Separation (Outside transition)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Magnetic.Word.Survey (Sheet ring circle position)
open Magnetic.Word.Cross (Place Full Push)
open Magnetic.Word.Random (Kernel)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m t H N D : ℕ}
    {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    {u : Site} {S : Finset Site} (a : inputs K (ring u H) t ⊆ S)
    (hS : S ⊆ box (2*D)) (P : Place D H N (extent m t)) (hH : H ≤ N)
    (b : Law A)

local notation "Ω" => Full A A (extent m t) H N
local notation "R" => power (Meet.Terminal.rule hc) t
local notation "E" => Equiv.trans (Ring.divide A (Nat.div_le_self H 2))
  (Equiv.prodCongr (Equiv.refl _) (Equiv.symm (position (A := A) u H)))

def shell : Kernel (↥S → A) (↥(ring u H) → A) where
  mass y o := circle K a o y
  nonneg y o := ((rows K _ _ (project a y)).positive o).le
  one y := (rows K _ _ (project a y)).total

include hc in
theorem row [Nonempty A] (hz : P.z = width (extent m t) • u)
    (w : Word (Word A (extent m t)) N) (y : Word A H) :
    (transition (Ring.hide b (H/2) R) (extract hH w)).mass y =
      (noisy (Cross.auxiliary b H) (shell a)).mass (crop hS (P.portion w)) (E y) := by
  rw [Cross.noise_mass]
  refine congrArg (_ * ·) ?_
  let c := Classical.arbitrary A
  let x : Ω := (fun _ => c,w)
  let o := (position u H (A := A)).symm (extra (H/2) y)
  have he := Survey.world_row hc c t P u hz hH x o
  unfold o at he
  rw [Equiv.apply_symm_apply] at he
  refine he.symm.trans ?_
  refine congrArg (fun v => (rows K (ring u H) t v).mass o) (funext fun j => ?_)
  exact Survey.world_view c P x ⟨j.val,Critical.Cut.box_subset
    (by omega : 2*D ≤ 4*D) (hS (a j.property))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent
end
