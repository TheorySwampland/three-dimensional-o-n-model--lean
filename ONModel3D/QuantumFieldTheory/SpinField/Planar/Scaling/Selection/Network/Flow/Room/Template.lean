module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Surround
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Margin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds at the two sides of an opened sphere. The templates are legal there and leave the active point on the other side clear. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Metric MeasureTheory
open Volume (Space center dist_center)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Classical

variable {A B : ℝ} {q s : Sphere} {w : Family} {i j : Item}
    {k : ℕ} {S : Finset Space} {z : Space}
variable {v : Family} {m n : ℕ} {t : Spacing} {x y : Point 2}
variable {κ : Type} {F : Frame κ} {l : Fin w.1} {b : Fin F.ends.count}

theorem of_fit (h : Fit F) : Ratio F.protect F.ratio.val :=
  ⟨by linarith only [h.protect],h.ratio⟩

theorem lower_template (h : Fit F) (s : Sphere) (b : Fin F.ends.count)
    (i : Fin ((F.ends.inner b).at F.ends.unit s).1) :
    let x := ((F.ends.inner b).at F.ends.unit s).2 i
    radius (x.center-s.1) + F.protect*x.last F.ratio.val < 3/4*s.2.val := by
  change radius (s.1+s.2.val • (F.ends.inner b).point i - s.1) +
    F.protect*(F.ends.unit.val*s.2.val) < _
  rw [add_sub_cancel_left,Stress.Geometry.radius_smul s.2.property.le]
  linarith only [mul_lt_mul_of_pos_left (h.low b i) s.2.property,
    mul_lt_mul_of_pos_left h.tiny s.2.property]

theorem upper_template (h : Fit F) (s : Sphere) (b : Fin F.ends.count)
    (i : Fin ((F.ends.outer b).at F.ends.unit s).1) :
    let x := ((F.ends.outer b).at F.ends.unit s).2 i
    7/4*s.2.val + F.protect*x.last F.ratio.val < radius (x.center-s.1) ∧
      radius (x.center-s.1) + F.protect*x.last F.ratio.val < 5*s.2.val := by
  change 7/4*s.2.val + F.protect*(F.ends.unit.val*s.2.val) <
    radius (s.1+s.2.val • (F.ends.outer b).point i - s.1) ∧
    radius (s.1+s.2.val • (F.ends.outer b).point i - s.1) +
    F.protect*(F.ends.unit.val*s.2.val) < 5*s.2.val
  rw [add_sub_cancel_left,Stress.Geometry.radius_smul s.2.property.le]
  have hr : 0 < s.2.val := s.2.property
  constructor
  · linarith only [mul_lt_mul_of_pos_left (h.high b i).1 hr,mul_lt_mul_of_pos_left h.tiny hr]
  linarith only [mul_lt_mul_of_pos_left (h.high b i).2 hr,mul_lt_mul_of_pos_left h.tiny hr,hr]

theorem inner_small (h : Fit F) (s : Sphere) (b : Fin F.ends.count)
    (i : Fin ((F.ends.inner b).at F.ends.unit s).1) :
    Small F.protect F.ratio.val s (((F.ends.inner b).at F.ends.unit s).2 i) :=
  lt_trans (lower_template h s b i)
    (mul_lt_mul_of_pos_right (by linarith only [h.one]) s.2.property)

theorem outer_small (h : Fit F) (s : Sphere) (b : Fin F.ends.count)
    (i : Fin ((F.ends.outer b).at F.ends.unit s).1) :
    Small F.protect F.ratio.val s (((F.ends.outer b).at F.ends.unit s).2 i) :=
  lt_trans (upper_template h s b i).2
    (mul_lt_mul_of_pos_right (by linarith only [h.protect]) s.2.property)

theorem Inside.apart_template (hi : Inside F.protect F.ratio.val s i) (h : Fit F)
    (b : Fin F.ends.count) (m : Fin ((F.ends.outer b).at F.ends.unit s).1) :
    Apart F.protect F.ratio.val i (((F.ends.outer b).at F.ends.unit s).2 m) := by
  let j := ((F.ends.outer b).at F.ends.unit s).2 m
  have ht : 7/4*s.2.val + F.protect*j.last F.ratio.val < radius (j.center-s.1) :=
    (upper_template h s b m).1
  have hs : radius (i.center-s.1) + F.protect*i.last F.ratio.val < s.2.val :=
    lt_of_lt_of_le hi (div_le_self s.2.property.le h.one)
  change F.protect*i.last F.ratio.val + F.protect*j.last F.ratio.val < radius (i.center-j.center)
  have hr : 0 < s.2.val := s.2.property
  linarith only [ht,hs,hr,triangle j.center i.center s.1,radius_flip i.center j.center]

theorem Cut.cap_left (c : Cut F.protect F.ratio.val w s k l) (h : Fit F) (b : Fin F.ends.count) :
    Legal F.protect F.ratio.val (join (innerPart F.ratio.val s w)
      ((F.ends.outer b).at F.ends.unit s)).2 :=
  Legal.join c.inner_legal ((h.outer b).legal s)
    fun i j => Or.inl ((c.inside i).apart_template h b j)

theorem Cut.cap_right (c : Cut F.protect F.ratio.val w s k l) (h : Fit F) (b : Fin F.ends.count) :
    Legal F.protect F.ratio.val (join (outerPart F.ratio.val F.ratio.property s w)
      ((F.ends.inner b).at F.ends.unit s)).2 :=
  Legal.join c.outer_legal ((h.inner b).legal s)
    fun i j => ((inner_small h s b j).free (c.outside i)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
