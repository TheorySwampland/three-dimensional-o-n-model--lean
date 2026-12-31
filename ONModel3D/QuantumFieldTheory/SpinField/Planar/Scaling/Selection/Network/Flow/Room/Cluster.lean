module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Divide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A physical template is a uniformly bounded cluster at its sphere. This remains true when a larger temporary radius is used for the cut. -/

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

def Fits (t : Pattern) : Prop := ∀ i, radius (t.point i) ≤ 4

theorem fits_inner (h : Fit F) (b : Fin F.ends.count) : Fits (F.ends.inner b) :=
  fun i => (h.low b i).le.trans (by norm_num)

theorem fits_outer (h : Fit F) (b : Fin F.ends.count) : Fits (F.ends.outer b) :=
  fun i => (h.high b i).2.le

theorem Fits.cluster {t : Pattern} (ht : Fits t) (h : Fit F)
    (hk : t.size ≤ k) (q : Sphere) :
    Cluster F.ratio.val k 4 F.ends.unit.val q (t.at F.ends.unit q) := by
  have hr : 0 < q.2.val := q.2.property
  have hu : F.ends.unit.val ≤ 4 := h.unit_le.trans (by norm_num)
  refine ⟨by norm_num,F.ends.unit.property,hu,t.count_at _ _,hk,fun i => ?_,fun _ => le_rfl,
    fun _ => mul_le_mul_of_nonneg_right hu hr.le⟩
  change radius (q.1 + q.2.val • t.point i - q.1) ≤ _
  rw [add_sub_cancel_left,Stress.Geometry.radius_smul hr.le,mul_comm]
  exact mul_le_mul_of_nonneg_right (ht i) hr.le

theorem Fits.wide {t : Pattern} (ht : Fits t) (h : Fit F)
    (hk : t.size ≤ k) (q : Sphere) :
    Cluster F.ratio.val k 1 (F.ends.unit.val/8) (Room.wide q) (t.at F.ends.unit q) := by
  have hr : 0 < q.2.val := q.2.property
  have hu := ht.cluster h hk q
  refine ⟨le_rfl,div_pos F.ends.unit.property (by norm_num),by linarith only [h.unit_le],
    hu.count,hk,fun i => (hu.center i).trans ?_,fun i => ?_,fun i => (hu.last i).trans ?_⟩
  · change 4*q.2.val ≤ 1*(8*q.2.val)
    linarith only [hr]
  · change F.ends.unit.val/8*(8*q.2.val) ≤ F.ends.unit.val*q.2.val
    exact le_of_eq (by ring)
  change 4*q.2.val ≤ 1*(8*q.2.val)
  linarith only [hr]

theorem seed_wide (B : ℝ) (s : Sphere) : Cluster B 1 1 (1/8) (wide s) (seed s) := by
  have hr : 0 < s.2.val := s.2.property
  refine ⟨le_rfl,by norm_num,by norm_num,count_seed s,le_rfl,fun _ => ?_,fun _ => ?_,fun _ => ?_⟩
  · change radius (s.1-s.1) ≤ 1*(8*s.2.val)
    rw [radial_zero]
    positivity
  · change 1/8*(8*s.2.val) ≤ s.2.val
    exact le_of_eq (by ring)
  change s.2.val ≤ 1*(8*s.2.val)
  linarith only [hr]

theorem Bill.add_comm (x y : Bill) : x+y = y+x := by
  change Bill.mk (x.items+y.items) (x.marks+y.marks) (x.size+y.size) =
    Bill.mk (y.items+x.items) (y.marks+x.marks) (y.size+x.size)
  rw [Nat.add_comm x.items,Nat.add_comm x.marks,_root_.add_comm x.size]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
