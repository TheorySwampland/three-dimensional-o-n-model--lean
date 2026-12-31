module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.List

/-! The action on unit-sphere templates respects both the direct and the inverted labels, with the same sign and unchanged inversion weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group

open Critical (Spacing)
open Eliminate (Label turned)
open QFTInfra.Foundation (Point)
open QFTInfra.CFT (inversion)
open Recovery.Letter.Restart.Symmetry (Group3 point point_linear)
open Letter.Packet.Field.Annulus.Symmetry (moved moved_label moved_point radius_point factor)

variable {a b : ℝ} {J : Type} [CommRing J] [Algebra ℝ J] (g : Group3)

def pattern (p : Pattern) : Pattern :=
  ⟨p.size,point g.1 ∘ p.point,g.2.perm ∘ p.color⟩

theorem action_pattern (p : Pattern) (τ : Spacing) :
    action J g (word J (p.at τ Frame.unit)) =
      algebraMap ℝ J (factor g.2 p.color) • word J ((pattern g p).at τ Frame.unit) := by
  have hp (p : Pattern) : word J (p.at τ Frame.unit) =
      ∏ i, token J (p.point i,τ*Frame.unit.2,p.color i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    change token J ((0 : Point 2) + (1:ℝ) • p.point i,τ*Frame.unit.2,p.color i) = _
    rw [one_smul,zero_add]
  rw [hp,hp,map_prod]
  simp only [action_token,letter,Finset.prod_smul,factor,map_prod]
  rfl

theorem pattern_direct (w : Label a b) :
    pattern g (Pattern.direct w) = Pattern.direct (turned g w) := by
  exact congrArg (fun z => (⟨w.val.length,z,g.2.perm ∘ w.val.label⟩ : Pattern)) (moved_point g w.val).symm

theorem pattern_inverted (w : Mobius.Table.Outside) :
    pattern g (Pattern.inverted w) = Pattern.inverted (turned g w) := by
  have hi (x : Point 2) : point g.1 (inversion x) = inversion (point g.1 x) := by
    rw [inversion,inversion,show QFTInfra.Foundation.radius (point g.1 x) =
      QFTInfra.Foundation.radius x from radius_point _ _]
    exact (point_linear g.1).map_smul _ _
  have he : point g.1 ∘ (inversion ∘ w.val.point) = inversion ∘ (moved g w.val).point := by
    rw [moved_point]
    exact funext fun i => hi _
  exact congrArg (fun z => (⟨w.val.length,z,g.2.perm ∘ w.val.label⟩ : Pattern)) he

theorem reflect (w : Mobius.Table.Outside) (Δ : ℝ) :
    Pattern.reflectFactor (turned g w) Δ = Pattern.reflectFactor w Δ := by
  rw [Book.reflect,Book.reflect]
  refine congrArg Inv.inv (Finset.prod_congr rfl fun i _ => ?_)
  change QFTInfra.Foundation.radius ((moved g w.val).point i)^(2*Δ) = _
  rw [moved_point]
  exact congrArg (fun r : ℝ => r^(2*Δ)) (radius_point g.1 (w.val.point i))

def Respects (f : Label a b → Space J) : Prop :=
  ∀ w, action J g (f w) = algebraMap ℝ J (factor g.2 w.val.label) • f (turned g w)

theorem direct (Δ : ℝ) (τ : Spacing) :
    Respects g (Orbit.direct (a := a) (b := b) J Δ τ Frame.unit) := by
  intro w
  rw [Orbit.direct,Orbit.direct,map_smul,action_pattern,pattern_direct,smul_comm]
  rfl

theorem inverted (Δ : ℝ) (τ : Spacing) :
    Respects g (Orbit.inverted J Δ τ Frame.unit) := by
  intro w
  rw [Orbit.inverted,Orbit.inverted,map_smul,action_pattern,pattern_inverted,reflect,smul_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group
end
