module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Subdivision.Center
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Merge the microscopic smooth test over exactly the children of a
parent. The resulting cap still uses the original physical points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow MeasureTheory Filter
open Atlas (Cell embed embed_norm)
open QFTInfra.Foundation (Point)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Critical (Spacing)
open Letter.Period.Magnetic (N)
open Real (exp)
open scoped Classical ENNReal

variable {κ : Type} {F : Frame κ} (M : Model F)
    {r δ ε : ℝ} {f : SpinTest 2}

open Finset
open Atlas.Cell (child Digit)
variable {n b : ℕ}

structure Division (n : ℕ) where
  part : ∀ j : Cell n, Disk (1/(n:ℝ)) j.center
  total : ∀ x, ∑ j, (part j).w x = 1

def partition (s : Atlas.Resolution) (N : ℕ) : Division (s.width N) where
  part j := {
    w := localWeight s N j
    measurable := (local_continuous ..).measurable
    nonneg := local_nonneg s N j
    upper := local_upper s N j
    near := fun x hx => (local_near s N hx).trans_eq (by unfold Atlas.Resolution.fine; ring) }
  total := local_sum s N

theorem sum_digit {V : Type} [AddCommMonoid V] (f : Cell (n*b) → V) :
    (∑ j : Cell n, ∑ i : Digit b, f (child j i)) = ∑ x, f x := by
  conv_rhs => rw [← Equiv.sum_comp (Cell.split n b) f,Fintype.sum_prod_type]
  rfl

namespace Division

variable (a : Division (n*b))

def merge (j : Cell n) (x : Point 2) := ∑ i : Digit b, (a.part (child j i)).w x

theorem sum (x : Point 2) : ∑ j, a.merge j x = 1 :=
  (sum_digit (fun x' => (a.part x').w x)).trans (a.total x)

theorem upper (j : Cell n) (x : Point 2) : a.merge j x ≤ 1 :=
  (single_le_sum (f := fun k => a.merge k x) (fun k _ => sum_nonneg fun i _ =>
    (a.part (child k i)).nonneg x) (mem_univ j)).trans_eq (a.sum x)

theorem half (hn : 0 < n) (hb : 2 ≤ b) : 1/((n*b:ℕ):ℝ) ≤ (1/(n:ℝ))/2 := by
  rw [Nat.cast_mul]
  have hx : (2:ℝ) ≤ b := by exact_mod_cast hb
  rw [← div_div]
  exact div_le_div_of_nonneg_left (div_pos zero_lt_one (Nat.cast_pos.mpr hn)).le (by norm_num) hx

theorem near (hn : 0 < n) (hb : 2 ≤ b) (j : Cell n) (i : Digit b) (x : Point 2)
    (h : (a.part (child j i)).w x ≠ 0) : dist (embed x) j.center < 4*(1/(n:ℝ)) := by
  have hd := Cell.parent_dist (show 0 < b by omega) (child j i)
  rw [Cell.parent_child,show 2/(n:ℝ) = 2 * (1/(n:ℝ)) by ring] at hd
  refine (dist_triangle _ (child j i).center _).trans_lt ?_
  linarith only [(a.part (child j i)).near x h,hd,half hn hb]

def up (hn : 0 < n) (hb : 2 ≤ b) : Division n where
  part j := {
    w := a.merge j
    measurable := Finset.measurable_fun_sum _ fun _ _ => (a.part _).measurable
    nonneg := fun x => sum_nonneg fun _ _ => (a.part _).nonneg x
    upper := a.upper j
    near := fun x h => by
      obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero h
      exact a.near hn hb j i x hi }
  total := a.sum

end Division

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
