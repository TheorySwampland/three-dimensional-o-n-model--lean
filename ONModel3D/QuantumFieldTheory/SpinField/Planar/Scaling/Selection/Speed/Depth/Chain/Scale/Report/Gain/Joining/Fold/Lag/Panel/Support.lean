module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Stem
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.CellTime
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Scale.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All finite outer templates and their own reference axes fit a single exponential box. The integer unit diverges uniformly for lags up to one quarter of the available depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Filter Finset Network Reference Critical
open Meet (window PositiveScale)
open Actual.Ancestor.Shift.Scale (Bounded radius)
open Actual.Ancestor
open Real (exp log)
open scoped Classical Topology

variable {κ : Type} (F : Flow.Frame κ) {l : Filter ℕ} {j : ℕ → ℕ}

def span : ℝ :=
  F.ends.unit.val + ∑ k, ∑ d, |QFTInfra.Foundation.radius ((F.ends.outer k).point d)|

def length : ℕ := ∑ k, (F.ends.outer k).size

def distance (i j : ℕ) := ⌊F.ends.unit.val / (mesh F i j).val⌋₊

theorem span_base : F.ends.unit.val ≤ span F :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

theorem span_pos : 0 < span F := F.ends.unit.property.trans_le (span_base F)

theorem radius_bound (k : Fin F.ends.count) (d : Fin (F.ends.outer k).size) :
    QFTInfra.Foundation.radius ((F.ends.outer k).point d) ≤ 9 * span F := by
  refine (le_abs_self _).trans ?_
  have hm : ∑ d, |QFTInfra.Foundation.radius ((F.ends.outer k).point d)| ≤
      ∑ k, ∑ d, |QFTInfra.Foundation.radius ((F.ends.outer k).point d)| :=
    single_le_sum (f := fun k => ∑ d, |QFTInfra.Foundation.radius ((F.ends.outer k).point d)|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ _)
  exact (single_le_sum (f := fun d => |QFTInfra.Foundation.radius ((F.ends.outer k).point d)|)
    (fun _ _ => abs_nonneg _) (mem_univ _)).trans (hm.trans
      ((le_add_of_nonneg_left F.ends.unit.property.le).trans
        (le_mul_of_one_le_left (span_pos F).le (by norm_num))))

theorem length_bound (i j : ℕ) (k : Fin F.ends.count) :
    (marks F i j k).length ≤ length F := by
  simp only [marks,List.length_ofFn]
  exact single_le_sum (f := fun k => (F.ends.outer k).size)
    (fun _ _ => Nat.zero_le _) (mem_univ k)

theorem support_marks (i j : ℕ) (k : Fin F.ends.count) (d : Survey.Index (marks F i j k)) :
    ((marks F i j k).get d).1 ∈ box (Signal.limit (mesh F i j) (span F)) ∧
      ((marks F i j k).get d).2.1 = distance F i j := by
  let m := F.ends.outer k
  have h₀ : (marks F i j k).length = m.size := List.length_ofFn
  have he : (marks F i j k).get d =
      (Collision.cell (mesh F i j) (m.point (Fin.cast h₀ d)),distance F i j,
        m.color (Fin.cast h₀ d)) := List.get_ofFn (fun n : Fin m.size =>
          (Collision.cell (mesh F i j) (m.point n),distance F i j,m.color n)) d
  rw [he]
  exact ⟨Signal.bound _ (radius_bound F _ _),rfl⟩

theorem distance_le (i j : ℕ) :
    distance F i j ≤ Signal.limit (mesh F i j) (span F) := by
  apply Nat.cast_le (α := ℝ) |>.mp
  refine (Nat.floor_le (div_pos F.ends.unit.property (mesh F i j).property).le).trans ?_
  refine le_trans ?_ (Nat.le_ceil _)
  apply div_le_div_of_nonneg_right _ (mesh F i j).property.le
  exact (span_base F).trans ((le_mul_of_one_le_left (span_pos F).le
    (by norm_num : (1:ℝ) ≤ 9)).trans (le_add_of_nonneg_left (mesh F i j).property.le))

theorem distance_top (D : ℕ) :
    ∀ᶠ j in atTop, ∀ i : ℕ, 4*i ≤ j → D ≤ distance F i j := by
  obtain ⟨N,h⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt F.period_gt).eventually_ge_atTop
      ((D:ℝ) / F.ends.unit.val))
  filter_upwards [eventually_ge_atTop (2*N)] with j hj i hi
  refine Nat.le_floor ?_
  have he : F.period^j / F.period^i = F.period^(j-i) := by
    rw [div_eq_iff (pow_pos F.period_pos i).ne',← pow_add,Nat.sub_add_cancel (by omega : i ≤ j)]
  change (D:ℝ) ≤ F.ends.unit.val / (F.period^i / F.period^j)
  rw [div_eq_mul_inv,inv_div,he,mul_comm]
  exact (div_le_iff₀ F.ends.unit.property).mp (h (j-i) (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
