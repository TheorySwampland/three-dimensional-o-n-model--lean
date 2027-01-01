module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Bulk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Dyadic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Count mesh points at the origin and at a translated physical
center with the same constant. The translation need not preserve
the physical grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant

open Real Set Metric Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame dyadicCost dyadicCost_ge dyadic)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {F : Frame} {D : Finset Site} {x : Point 2} {R δ K C T u v : ℝ}
    {y : Site → ℝ} {f : Site → ℝ}

def bulk (F : Frame) := (exp F.t ^ 3)⁻¹

theorem bulk_pos (F : Frame) : 0 < bulk F := by unfold bulk; positivity

def Enclosed (F : Frame) (y : Site → ℝ) (C : ℝ) :=
  ∀ {D : Finset Site} {R : ℝ}, 1 ≤ R → (∀ z ∈ D, y z ≤ R) →
    (D.card:ℝ)*bulk F ≤ C*R^3

def capacity : ℝ := 27*9^3*2^3

theorem capacity_pos : 0 < capacity := by unfold capacity; positivity

theorem ball_price (ht : 0 ≤ F.t) (x : Point 2) :
    Enclosed F (fun z => dist (F.position z) x) capacity := by
  intro D R hr h
  have hp := zero_lt_one.trans_le hr
  have hc := capacity_pos
  rcases D.eq_empty_or_nonempty with he|⟨y,hy⟩
  · rw [he,Finset.card_empty,Nat.cast_zero,zero_mul]
    positivity
  have h₁ : 1 ≤ (2*R)*exp F.t :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hr]) (one_le_exp ht)
  have h₂ : D.card ≤ (box (F.extent (2*R))).card := by
    refine Finset.card_le_card_of_injOn (fun z => z-y) ?_ (fun _ _ _ _ e => sub_left_inj.mp e)
    intro z hz
    have he := (dist_triangle_right (F.position z) (F.position y) x).trans
      (add_le_add (h z hz) (h y hy))
    rw [dist_eq_norm,← Frame.position_sub,Frame.position_norm,div_le_iff₀ (exp_pos _),
      ← two_mul] at he
    rw [Finset.mem_coe,mem_box_norm,Frame.extent]
    exact he.trans ((by linarith only [h₁] : 2*R*exp F.t ≤ 8*(2*R*exp F.t)).trans (Nat.le_ceil _))
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₂) (bulk_pos F).le).trans
    ((Frame.extent_volume h₁).trans_eq (by unfold capacity; ring))

theorem center_price (ht : 0 ≤ F.t) :
    Enclosed F (fun z => ‖F.position z‖) capacity := by
  intro D R hr h
  exact ball_price ht 0 hr (fun z hz => by simpa only [dist_zero_right] using h z hz)

def proximity (F : Frame) (x : Point 2) (z : Site) :=
  min ‖F.position z‖ (1 + dist (F.position z) x)

theorem proximity_price (ht : 0 ≤ F.t) (x : Point 2) :
    Enclosed F (proximity F x) (2*capacity) := by
  intro D R hR h
  let p := fun z => ‖F.position z‖ ≤ R
  have h₁ := center_price ht (D := D.filter p) hR (fun _ hz => (Finset.mem_filter.mp hz).2)
  have h₂ := ball_price ht x (D := D.filter fun z => ¬p z) hR (by
    intro z hz
    obtain ⟨hz,hp⟩ := Finset.mem_filter.mp hz
    exact (le_add_of_nonneg_left one_pos.le).trans ((min_le_iff.mp (h z hz)).resolve_left hp))
  rw [← Finset.card_filter_add_card_filter_not (s := D) p,Nat.cast_add,add_mul]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant
end
