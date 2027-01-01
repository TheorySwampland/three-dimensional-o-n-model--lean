module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Region
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On the opposite side of a cut, old magnetic legs avoid the active ball automatically. The definition of the integration set handles the new template legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology
variable {x y : Point 2}

variable {side : Bool} {a₀ : Fin w.1}
open Motor (word capped hull opposite)

def Separate (q : Sphere) (y : Point 2) (x : Item) : Prop :=
  q.2.val/2 ≤ max (radius (y-x.center)) x.first ∧
    (x.marks = 0 → x.first ≤ radius (y-x.center))

theorem Inside.separate {a : Item} (ha : Inside A B q a) (h : Ratio A B)
    (hy : q.2.val ≤ radius (y-q.1)) : Separate q y a := by
  have hc : radius (a.center-q.1) + A*a.last B < q.2.val/A := ha
  have ht : q.2.val/A ≤ q.2.val/2 :=
    div_le_div_of_nonneg_left q.2.property.le zero_lt_two (by linarith only [h.protect])
  have hd := triangle y a.center q.1
  have hl := (a.first_le h.large.le).trans (le_mul_of_one_le_left
    (a.last_pos h.large.le).le h.one)
  have hp := a.first_pos
  have hr : 0 < q.2.val := q.2.property
  exact ⟨le_max_of_le_left (by linarith only [hc,ht,hd,hl,hy,hp]),fun _ =>
    by linarith only [hc,ht,hd,hl,hy,hp,hr]⟩

theorem Outside.separate {a : Item} (ha : Outside A B q a) (h : Ratio A B)
    (hy : radius (y-q.1) < q.2.val) : Separate q y a := by
  have hr : 0 < q.2.val := q.2.property
  have ht := mul_le_mul_of_nonneg_right h.protect hr.le
  have hu := radial_pos a.center q.1
  rcases ha with ha|ha
  · have hd := triangle a.center y q.1
    rw [radius_flip a.center y] at hd
    have hl := (a.first_le h.large.le).trans (le_mul_of_one_le_left
      (a.last_pos h.large.le).le h.one)
    have hp := a.first_pos
    refine ⟨le_max_of_le_left ?_,fun _ => ?_⟩ <;>
      linarith only [ha,ht,hd,hl,hy,hp,hr]
  refine ⟨le_max_of_le_right (by linarith only [ha,hu,ht,hr,a.hole_le h.one]),?_⟩
  intro hm
  rcases a with a|a
  · change _ + _ < (0:ℝ) at ha
    linarith only [ha,hu,ht,hr]
  exact False.elim (Nat.succ_ne_zero _ hm)

theorem Pane.separate (hw : Pane F side w q) (hf : Fit F)
    (hy : ((w,q),y) ∈ opposite F N side b) (i : Fin w.1) : Separate q y (w.2 i) := by
  cases side
  · exact Outside.separate (hw.position i) (of_fit hf) hy.1
  exact Inside.separate (hw.position i) (of_fit hf) hy.1.1

theorem Pane.avoids (hw : Pane F side w q) (hm : Margins F N) (hf : Fit F)
    (hy : ((w,q),y) ∈ opposite F N side b) :
    Avoids F N (capped F side b (w,q)) y := by
  refine avoid_join (fun i hi => ((hw.separate hf hy i).2 hi).trans
    (le_mul_of_one_le_left (radial_pos _ _) (hm.hollow_one hf))) (fun j _ => ?_)
  let a := Motor.tip F side b j (w,q)
  have ht : F.pit N (a.center,a.scaleOf) ≤ radius (y-a.center) := hy.2 j
  rw [hm.pit,div_le_iff₀ (pow_pos F.period_pos _),mul_comm] at ht
  exact ht

theorem Pane.lower (hw : Pane F side w q) (hf : Fit F)
    (hy : ((w,q),y) ∈ opposite F N side b) :
    Lower (q.2.val / extent F N) y (capped F side b (w,q)) := by
  refine Lower.join (fun i => (div_le_div_of_nonneg_left q.2.property.le zero_lt_two
    (extent_two F N)).trans (hw.separate hf hy i).1) (fun j => le_max_of_le_right ?_)
  have hp := inv_pos.mpr F.ends.unit.property
  have hu : F.ends.unit.val⁻¹ ≤ extent F N :=
    (le_mul_of_one_le_left hp.le (by norm_num : (1:ℝ) ≤ 4)).trans (extent_unit _ _)
  have hh := inv_anti₀ hp hu
  rw [inv_inv] at hh
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right hh q.2.property.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
