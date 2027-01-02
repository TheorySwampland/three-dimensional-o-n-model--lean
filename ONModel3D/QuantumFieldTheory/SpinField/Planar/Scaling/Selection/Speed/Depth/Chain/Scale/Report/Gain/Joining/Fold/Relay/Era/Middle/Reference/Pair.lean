module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Original

/-! Both reference tokens are outside the last retained sensor. Their joint substitution therefore reads exactly the two lattice marks, with any common reference length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference

set_option maxHeartbeats 1300000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1536

open Critical Network
open Network.Flow (Frame Sphere Tuning)
open Network.Flow.Mark (Book Space Leg token)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest nearest_add)
open Lag.Puncture
open Density.Graph
open WordJet (Direction)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {t : F.Tone}
    {d r : Spacing} {z : Site} {x : Point 2} {j : ℕ}

def pair (y : Point 2) (r u : Spacing) (i : Fin 2) : Space Direction :=
  token Direction (y,u,i) * token Direction (y + Tile.axis r.val,u,i)

variable {Ω : Type} [Fintype κ] {b : Book κ} {a : Spacing} {n : ℕ}

local notation "δ" => 4 * Subtype.val (Signal.step F j * Layout.level F.ratio a n)
local notation "y" => anchor t j z

theorem pair_read (U : ℕ → Point 2 → Fin 2 → Ω → Direction)
    (M : Signal.Mark → Ω → Direction) (u : Spacing) (i : Fin 2)
    (h₀ : δ < radius x) (h₁ : δ < radius (x - Tile.axis r.val)) :
    Limb.place (Limb.joint b t (y + x) a n j U M) (pair y r u i) =
      M (z,⌊u.val/(Signal.step F j).val⌋₊,i) *
      M (z + Survey.axis ⌊r.val/(Signal.step F j).val⌋₊,⌊u.val/(Signal.step F j).val⌋₊,i) := by
  have hn : ¬ Limb.known F b (y+x) (Signal.step F j) a n (y,u,i) := by
    intro h
    apply h₀.not_ge
    have ht := Limb.known_radius h
    change radius (y - (y+x)) ≤ _ at ht
    rwa [Flow.radius_flip,add_sub_cancel_left] at ht
  have hm : ¬ Limb.known F b (y+x) (Signal.step F j) a n (y+Tile.axis r.val,u,i) := by
    intro h
    apply h₁.not_ge
    have ht := Limb.known_radius h
    change radius (y + Tile.axis r.val - (y+x)) ≤ _ at ht
    rwa [Flow.radius_flip,add_sub_add_left_eq_sub] at ht
  rw [pair,map_mul,Limb.place_token,Limb.place_token,Limb.joint,Limb.extend,
    ite_eq_right hn,Limb.extend,ite_eq_right hm,Function.comp_apply,Function.comp_apply,
    place_first,place_second]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference
end
