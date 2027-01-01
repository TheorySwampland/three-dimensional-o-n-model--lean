module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Queries
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Boxes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed outer cube at the observed generation suffices for the
entire physical chart. Its descendants cover every requested slot,
including the lowest spin readers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {m n ℓ N R : ℕ} {L : Layout m}
    {i j : L.Index} {a b : ℕ}

open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root.Block (tile index index_mem mem_tile center)
open Frontier.Letter.Physical (daughter Descends mem_below)
open Layer (Below)
variable {x y z : Site} {r : ℝ} {o : Space}
    {d : ℕ} {t : ↥L.nodes}

open Layer (Sensor Spot Pixel)
variable {σ : Sensor L} {v : ℕ} {p : Issue L n}

open Critical (mem_box_norm)
open Recovery.Layer.Band.Tree (combine index_iff child child_mem offset)
variable {C h : ℕ}

def cube (o : Space) (v R : ℕ) := ⌈dist o 0 + reach v R + 2⌉₊

def depthBox (m N C j : ℕ) := Experiment.reach m (N-j) C

theorem reach_lower (m j C : ℕ) :
    C*(width m:ℝ)^j ≤ (Experiment.reach m j C:ℝ) := by
  induction j with
  | zero => simp [Experiment.reach]
  | succ j ih =>
    rw [Layout.reach_succ,combine,pow_succ,← mul_assoc]
    push_cast
    exact (mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg _)).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem depthBox_lower (m ℓ C : ℕ) (ha : a ≤ N) :
    (C:ℝ) ≤ size m ℓ N a * depthBox m N C a := by
  have h := size_later m ℓ N a (N-a)
  rw [Nat.add_sub_of_le ha,size_self] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reach_lower m (N-a) C) (size_pos ..).le)
  rw [mul_left_comm,← h,mul_one]

theorem axis_norm (hc : 0 < r) (x : Site) :
    dist (axis r x) 0 = r*‖x‖ := by
  have h : axis r 0 = 0 := by funext i; simp [axis]
  rw [← h,axis_dist hc,dist_zero_right]

theorem cube_mem (ha : a ≤ N)
    (hx : dist o (centerAt m ℓ N a x) ≤ reach v R+1) :
    x ∈ box (depthBox m N (cube o v R) a) := by
  have h := dist_triangle (centerAt m ℓ N a x) o 0
  rw [dist_comm _ o,centerAt,axis_norm (size_pos ..)] at h
  unfold centerAt at hx
  apply mem_box_norm.mpr
  apply le_of_mul_le_mul_left _ (size_pos m ℓ N a)
  refine le_trans ?_ (depthBox_lower m ℓ _ ha)
  change _ ≤ (⌈dist o 0 + reach v R + 2⌉₊:ℝ)
  refine le_trans ?_ (Nat.le_ceil (dist o 0 + reach v R + 2))
  linarith only [h,hx]

theorem cube_root (hx : dist o (loc m ℓ N x) ≤ reach v R) :
    index 0 (Layout.radius m ℓ N) x ∈ box (cube o v R) := by
  have hh := locate (m := m) (ℓ := ℓ) (N := N) x N
  rw [size_self] at hh
  have h := cube_mem (m := m) (ℓ := ℓ) (N := N) (o := o) (v := v) (R := R) le_rfl
    ((dist_triangle _ _ _).trans ((add_le_add hx hh.le).trans
      (add_le_add le_rfl (by norm_num : (1:ℝ)/2 ≤ 1))))
  simpa only [depthBox,Nat.sub_self,Experiment.reach] using h

theorem cube_slot (ha : L.level i ≤ N) (hx : dist o (point L ℓ N i) ≤ reach v R) :
    L.slot i ∈ box (depthBox m N (cube o v R) (L.level i)) :=
  cube_mem (ℓ := ℓ) ha (hx.trans (le_add_of_nonneg_right zero_le_one))

theorem cube_parent {p : Pixel L}
    (hx : dist o (point L ℓ (h+1) (.inl p)) ≤ reach v R) :
    p.1.val ∈ box (Experiment.reach m h (cube o v R)) := by
  have h₀ := cube_slot (Nat.zero_le _) hx
  change child m p.1.val p.2 ∈ box (Experiment.reach m (h+1) (cube o v R)) at h₀
  rwa [Layout.reach_succ,← index_iff,mem_tile.mp (child_mem ..)] at h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
