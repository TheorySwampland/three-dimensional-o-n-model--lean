module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Embed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Small observation caps lie strictly inside their chosen side
and different cells have disjoint caps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open WithLp Matrix
open scoped RealInnerProductSpace ContDiff Topology Classical

open Letter.Packet.Field.Plane (above mirrorTest mirror_test_apply)
open Function (HasTemperateGrowth)
open Metric Set



theorem tick_lower {n : ℕ} (i : Fin (2*n)) : gap n ≤ |tick i| := by
  have hn : 0 < n := by have := i.isLt; omega
  by_cases hi : i.val < n
  · have h : (i.val:ℝ)+1 ≤ n := by exact_mod_cast hi
    refine le_trans ?_ (neg_le_abs _)
    rw [gap,tick]
    field_simp
    linarith
  have h : (n:ℝ) ≤ i.val := by exact_mod_cast le_of_not_gt hi
  refine le_trans ?_ (le_abs_self _)
  rw [gap,tick]
  field_simp
  linarith

theorem Cell.margin {n : ℕ} (u : Cell n) (i : Fin 4) : gap n / 2 ≤ |u.center i| := by
  have hn : 0 < n := by have := (u.2.2 0).isLt; omega
  have hp : gap n ≤ |u.pivot i| := by
    rcases Fin.eq_self_or_eq_succAbove u.1 i with h|⟨j,h⟩
    · rw [h,fixed_abs]
      exact gap_le hn
    rw [h,free]
    exact tick_lower _
  change _ ≤ |‖u.pivot‖⁻¹ * u.pivot i|
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_eq_div]
  exact div_le_div₀ (abs_nonneg _) hp u.pivot_pos u.upper

namespace Resolution

variable (s : Resolution) (m : ℕ)
def room := gap (s.width m) / 32
def cap (i : Fin (s.count m)) := {x : Point 2 | dist (embed x) (s.center m i) < s.room m}

theorem room_pos : 0 < s.room m := div_pos (gap_pos (s.width_pos _)) (by norm_num)

theorem cap_open (i : Fin (s.count m)) : IsOpen (s.cap m i) :=
  isOpen_lt (embed_continuous.dist continuous_const) continuous_const

theorem cap_side {i : Fin (s.count m)} (hi : i ∈ s.side m) : s.cap m i ⊆ above := by
  intro x hx
  have hu : 0 < s.center m i 0 := (s.side_iff m i).mp hi
  have hv : gap (s.width m) / 2 ≤ |s.center m i 0| := Cell.margin _ 0
  have hh := (component_dist (embed x) (s.center m i) 0).trans_lt hx
  rw [abs_of_pos hu] at hv
  rw [← embed_half]
  change 0 < embed x 0
  unfold room at hh
  linarith only [hu,hv,(abs_lt.mp hh).1]

theorem cap_separate {i j : Fin (s.count m)} (h : i ≠ j) :
    Disjoint (s.cap m i) (s.cap m j) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hp : gap (s.width m) / 8 ≤ dist (s.center m i) (s.center m j) :=
    Cell.separate _ _ ((number _).injective.ne h)
  have hd := (dist_triangle_left (s.center m i) (s.center m j) (embed x))
  unfold cap at hx hy
  change dist (embed x) _ < gap (s.width m)/32 at hx hy
  linarith only [hp,hd,hx,hy,gap_pos (s.width_pos m)]

end Resolution

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
