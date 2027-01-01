module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Generator.Seed

/-! The space of compatible observations on strict intermediate widths is linear, even when the numbers of legs of the graphs are unbounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior

open Finset Network Network.Flow
open Acceleration.Start (damp)
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {B : ℝ} {η θ : Wide} {X : Finset Site} (D : Record F W η θ B X)

abbrev Band (η θ : Wide) := {a : Wide // η.val < a.val ∧ a.val ≤ θ.val}

def space : Submodule ℝ (Band η θ → Table.Map W) where
  carrier := {f | ∀ a b : Band η θ, a.val.val ≤ b.val.val → ∀ w,
    damp F (b.val.val-a.val.val) (D.graph w) * f a w = f b w}
  zero_mem' := by intro a b _ w; change _ * (0:ℝ) = 0; rw [mul_zero]
  add_mem' := by
    intro f g hf hg a b h w
    change _ * (f a w + g a w) = f b w + g b w
    rw [mul_add,hf a b h,hg a b h]
  smul_mem' := by
    intro c f hf a b h w
    change _ * (c * f a w) = c * f b w
    rw [mul_left_comm,hf a b h]

def extend (x : space D) (a : Wide) : Table.Map W :=
  if h : η.val < a.val ∧ a.val ≤ θ.val then x.val ⟨a,h⟩ else 0

theorem extend_eq (x : space D) (a : Band η θ) : extend D x a = x.val a := by
  rw [extend,dite_eq_left a.property]

theorem extends_width (x : space D) : D.Matches (extend D x) := by
  intro a b ha hab hb w
  rw [extend,dite_eq_left ⟨ha,hab.trans hb⟩,extend,dite_eq_left ⟨ha.trans_le hab,hb⟩]
  exact x.property ⟨a,ha,hab.trans hb⟩ ⟨b,ha.trans_le hab,hb⟩ hab w

def valueAt (a : Band η θ) : space D →ₗ[ℝ] Table.Map W where
  toFun x := x.val a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ext {x y : space D}
    (h : ∀ (a : Band η θ) w, valueAt D a x w = valueAt D a y w) : x = y :=
  Subtype.ext (funext fun a => Table.ext (h a))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior
end
