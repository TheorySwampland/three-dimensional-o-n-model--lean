module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Match.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Conditions
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Arm

/-! A dilation by a period power carries the old clearance and
the inserted arm into the new units together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Match

open Network Network.Flow
open Flow.Mark.Book (motion motion_pattern)
open Flow.Slot (shrinkBy)
open Critical (Spacing)
open QFTInfra.Foundation (radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {v : Flow.Family} {g : Sphere} {p : ℤ}
    {a : Spacing}

theorem clear (ha : a.val = F.period^p) (hc : Room.ClearAt F v g) :
    Room.ClearAt F (shrinkBy a v) (motion a g) := by
  refine ⟨(legal_scale _ _).mpr hc.legal,Flow.Slot.tuned_shrink F ha hc.tuned,?_,?_⟩
  · obtain ⟨r,hr⟩ := hc.power
    refine ⟨p+r,?_⟩
    change a.val * g.2.val = _
    rw [ha,hr,zpow_add₀ F.period_pos.ne']
  intro i
  change a.val*g.2.val + F.protect * ((v.2 i).scale a).last F.ratio.val <
      radius (((v.2 i).scale a).center - a.val • g.1) ∨
    radius (((v.2 i).scale a).center - a.val • g.1) + a.val*g.2.val <
      ((v.2 i).scale a).hole F.protect
  rw [Item.center_scale,Item.last_scale,Item.hole_scale,← smul_sub,
    Stress.Geometry.radius_smul a.property.le,mul_left_comm F.protect,← mul_add,← mul_add,
    mul_lt_mul_iff_right₀ a.property,mul_lt_mul_iff_right₀ a.property]
  exact hc.clear i

theorem ring (a : Spacing) (g : Sphere) (n : ℕ) :
    shrinkBy a (Flow.ring g n) = Flow.ring (motion a g) n := by
  cases n with
  | zero => exact Sigma.ext rfl (heq_of_eq (funext fun i => Fin.elim0 i))
  | succ n => rfl

theorem radius_change (a d : Spacing) (q : Sphere) :
    motion a (resize d q) = resize d (motion a q) :=
  Prod.ext rfl (Subtype.ext (mul_left_comm _ _ _))

theorem arm (a B τ : Spacing) (p : Flow.Pattern) (q : Sphere) (n : ℕ) :
    shrinkBy a (Flow.arm B τ p q n) = Flow.arm B τ p (motion a q) n := by
  rw [Flow.arm,Flow.arm,Flow.Mark.scale_join,ring,motion_pattern,radius_change,radius_change]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Match
end
