module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Similar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Conditions

/-! Apply the center character at a translated ordinary point, with the same exterior word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Mark
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Print (Character)
open scoped Classical

namespace Wall

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {O : Family} {g : Sphere} {L : Space J →ₗ[J] J}
    {χ : ℝ → J} (hf : Fit F) (hs : Similar L)
    (hχ : Character χ) (hu : ∀ τ : Spacing, Center L τ (χ τ.val⁻¹))

def center (g : Sphere) (w : Family) : Family :=
  ⟨w.1,fun i => .inl (placeLeg (-g.1,Frame.unit.2) (w.2 i).pin)⟩

theorem coordinate (i : Fin O.1) : ((center g O).2 i).center = -g.1 + (O.2 i).center := by
  change -g.1 + (1:ℝ) • (O.2 i).pin.1 = _
  rw [one_smul]
  cases O.2 i <;> rfl

include hf in
theorem exterior (hc : Room.ClearAt F O g) (hp : Plain O) : Exterior (center g O) := by
  have ha := plain_interior hf hc.legal hp
  refine ⟨fun _ => rfl,fun i j he => ha.2 ?_,fun i he => ?_⟩
  · dsimp only at he
    erw [coordinate,coordinate] at he
    exact add_left_cancel he
  erw [coordinate] at he
  have hz : (O.2 i).center = g.1 := add_left_cancel (he.trans (neg_add_cancel g.1).symm)
  have hl := hc.clear i
  rw [hz,sub_self,Mobius.Table.radius_zero] at hl
  have hx := hp i
  rcases hz : O.2 i with z|z
  · rw [hz] at hl
    exact hl.elim (add_pos g.2.property (mul_pos hf.pos z.2.1.property)).not_gt
      (add_pos_of_nonneg_of_pos le_rfl g.2.property).not_gt
  rw [hz] at hx
  exact Nat.succ_ne_zero _ hx

omit [Algebra ℝ J] in
include hs in
theorem relocate (d : Spacing) (c : Fin 2) :
    view L O (word J (leaf ((g.1,d),c))) =
      moment L (join (center g O) (leaf ((0,d),c))) := by
  have hd : placeLeg (-g.1,Frame.unit.2) (g.1,d,c) = (0,d,c) :=
    Prod.ext (by change -g.1 + (1:ℝ) • g.1 = 0; rw [one_smul,neg_add_cancel])
      (Prod.ext (Subtype.ext (one_mul d.val)) rfl)
  rw [view_word,moment,moment,word_join,word_join,word_leaf,word_leaf,
    ← hs (-g.1,Frame.unit.2),map_mul,affine_token,affine_product]
  dsimp only
  rw [hd]
  rfl

omit [Algebra ℝ J] in
include hf hs hχ hu in
theorem leg (hc : Room.ClearAt F O g) (hp : Plain O) (c : Fin 2) (d : Spacing) :
    view L O (word J (leaf ((g.1,d),c))) =
      χ d.val * moment L (join (center g O) (leaf (Frame.unit,c))) := by
  rw [relocate hs (g := g),← hu d _ (exterior hf hc hp) c,
    ← mul_assoc,mul_comm (χ d.val),hχ.inv d.property,one_mul]

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
