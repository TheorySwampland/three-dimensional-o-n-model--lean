module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Station
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Exchange adjacent chart ticks in pairs to leave two distinguishable classes of cells at bounded distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Spherical.Atlas
open scoped Classical
variable {n : ℕ}

def swapTick (i : Fin (2*n)) : Fin (2*n) :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1,by split <;> omega⟩

theorem swap_twice (i : Fin (2*n)) : swapTick (swapTick i) = i := by
  apply Fin.ext
  simp only [swapTick]
  split_ifs <;> omega

theorem tick_shift (hn : 0 < n) (i : Fin (2*n)) :
    |tick i - tick (swapTick i)| ≤ 1/(n:ℝ) := by
  have h₁ : ((swapTick i).val:ℝ) ≤ (i.val:ℝ) + 1 := by
    exact_mod_cast (show (swapTick i).val ≤ i.val+1 from by simp only [swapTick]; split <;> omega)
  have h₂ : (i.val:ℝ) ≤ ((swapTick i).val:ℝ) + 1 := by
    exact_mod_cast (show i.val ≤ (swapTick i).val + 1 from by simp only [swapTick]; split <;> omega)
  rw [tick,tick,sub_sub_sub_cancel_right,← sub_div,abs_div,abs_of_pos
    (Nat.cast_pos.mpr hn : (0:ℝ) < n)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

def twin (x : Cell n) : Cell n := (x.1,x.2.1,fun j => swapTick (x.2.2 j))

def red (x : Cell n) : Prop := (x.2.2 0).val % 2 = 0

theorem twice (x : Cell n) : twin (twin x) = x := by
  simp [twin,swap_twice]

theorem changes (x : Cell n) : red (twin x) ↔ ¬ red x := by
  simp only [red,twin,swapTick]
  split <;> omega

theorem nearby (hn : 0 < n) (x : Cell n) :
    dist x.center (twin x).center ≤ 4*(1/(n:ℝ)) := by
  refine (radial_reduce x.center_norm (twin x).center_norm x.lower (twin x).lower).trans ?_
  rw [x.restore,(twin x).restore,show (4:ℝ) = 2*2 by norm_num,mul_assoc]
  refine mul_le_mul_of_nonneg_left (Spherical.Atlas.dist_le (by positivity) fun i => ?_) zero_le_two
  rcases Fin.eq_self_or_eq_succAbove x.1 i with hi|⟨j,rfl⟩
  · subst i
    change |x.pivot x.1 - (twin x).pivot (twin x).1| ≤ _
    rw [x.fixed,(twin x).fixed]
    change |(if x.2.1 then (1:ℝ) else -1) - (if x.2.1 then 1 else -1)| ≤ _
    rw [sub_self,abs_zero]
    positivity
  change |x.pivot (x.1.succAbove j) - (twin x).pivot ((twin x).1.succAbove j)| ≤ _
  rw [x.free,(twin x).free]
  exact tick_shift hn (x.2.2 j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
