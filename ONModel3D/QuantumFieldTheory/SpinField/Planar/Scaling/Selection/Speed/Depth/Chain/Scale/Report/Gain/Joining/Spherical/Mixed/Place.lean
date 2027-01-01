module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Graph
import Mathlib.Tactic.FieldSimp

/-! Transport every magnetic leg in its own tangent unit. The proxy
chain in the target chart keeps the same first center and the
linearized first radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Atlas (change)
variable {z w u : Atlas.Space} {x : Point 2}

def scale (z w : Atlas.Space) (x : Point 2) : Spacing :=
  ⟨Atlas.unit x / Atlas.unit (change z w x),
    div_pos (Atlas.unit_pos _) (Atlas.unit_pos _)⟩

def leg (z w : Atlas.Space) (t : Leg) : Leg :=
  (change z w t.1,scale z w t.1*t.2.1,t.2.2)

def item (z w : Atlas.Space) : Item → Item
  | .inl t => .inl (leg z w t)
  | .inr t => .inr (change z w t.1,scale z w t.1*t.2.1,t.2.2)

theorem center (z w : Atlas.Space) (i : Item) :
    (item z w i).center = change z w i.center := by cases i <;> rfl

theorem first (z w : Atlas.Space) (i : Item) :
    (item z w i).first = (scale z w i.center).val * i.first := by cases i <;> rfl

theorem last (z w : Atlas.Space) (i : Item) (B : ℝ) :
    (item z w i).last B = (scale z w i.center).val * i.last B := by
  cases i with
  | inl => rfl
  | inr => exact mul_assoc _ _ _

theorem marks (z w : Atlas.Space) (i : Item) :
    (item z w i).marks = i.marks := by cases i <;> rfl

theorem change_self (z : Atlas.Space) (x : Point 2) : change z z x = x := Atlas.coord_chart z x

theorem scale_self (z : Atlas.Space) (x : Point 2) (p : Spacing) : scale z z x * p = p := by
  apply Subtype.ext
  change Atlas.unit x / Atlas.unit (change z z x) * p.val = p.val
  rw [change_self,div_self (Atlas.unit_pos _).ne',one_mul]

theorem item_self (z : Atlas.Space) (i : Item) : item z z i = i := by
  cases i <;> simp [item,leg,scale_self,change_self]

theorem compose (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (h : x ∈ Atlas.openDomain z w) (u : Atlas.Space) :
    change w u (change z w x) = change z u x := by
  change Atlas.coord u (Atlas.chart w (change z w x)) = _
  rw [Atlas.chart_change hz hw h]
  rfl

theorem scale_compose (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (h : x ∈ Atlas.openDomain z w) (u : Atlas.Space) :
    scale w u (change z w x) * scale z w x = scale z u x := by
  apply Subtype.ext
  change Atlas.unit (change z w x) / Atlas.unit (change w u (change z w x)) *
    (Atlas.unit x / Atlas.unit (change z w x)) = Atlas.unit x / Atlas.unit (change z u x)
  rw [compose hz hw h]
  have h₁ := Atlas.unit_pos (change z w x)
  have h₂ := Atlas.unit_pos (change z u x)
  field_simp

theorem scale_two (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (h : x ∈ Atlas.openDomain z w)
    (u : Atlas.Space) (p : Spacing) :
    scale w u (change z w x) * (scale z w x * p) = scale z u x * p := by
  rw [← scale_compose hz hw h u]
  exact Subtype.ext (mul_assoc _ _ _).symm

theorem item_compose (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) {i : Item}
    (h : i.center ∈ Atlas.openDomain z w) (u : Atlas.Space) :
    item w u (item z w i) = item z u i := by
  cases i with
  | inl t =>
    change t.1 ∈ Atlas.openDomain z w at h
    simp only [item,leg,compose hz hw h,scale_two hz hw h]
  | inr t =>
    change t.1 ∈ Atlas.openDomain z w at h
    simp only [item,compose hz hw h,scale_two hz hw h]

namespace Graph

def place (g : Graph) (w : Atlas.Space) : Family :=
  ⟨g.word.1,fun i => item (g.pole i) w (g.word.2 i)⟩

theorem select_place (g : Graph) (w : Atlas.Space) {n : ℕ} (e : Fin n → Fin g.word.1) :
    (g.select e).place w = ⟨n,(g.place w).2 ∘ e⟩ := rfl

theorem single_place (z : Atlas.Space) (hz : ‖z‖ = 1) (w : Family) :
    (single z hz w).place z = w := by simp [place,single,item_self]

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
