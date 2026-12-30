module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Conjugate
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Positivity

/-! A single sequence of local contractions fits a countable table
when every finite prefix admits a simultaneous approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lift

open Filter
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Recover
open scoped Topology

def error (m : ℕ) : ℝ := 1 / ((m:ℝ)+1)

theorem error_pos (m : ℕ) : 0 < error m := by unfold error; positivity

variable {V : Ultrafilter Index} {P : Patch} {d : Index → ℕ}

private theorem error_limit (hn : Tendsto d V atTop) (R : ℝ) :
    Tendsto (fun i => error (d i) * R) V (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hn).mul_const R
  rwa [zero_mul] at h

private theorem dist_limit (V : Ultrafilter Index) (X : operators Wave.Layer)
    (x y : sections Wave.Layer) :
    Tendsto (fun i => ‖X.val i (x.val i) - y.val i‖) V
      (𝓝 ‖operator V X (vector V x) - vector V y‖) := by
  rw [operator_vector,← map_sub]
  exact norm_vector V _

private theorem dual (V : Ultrafilter Index) (X : operators Wave.Layer) :
    operator V (dagger X) = star (operator V X) :=
  operator_adjoint V (.of_forall fun _ => rfl)

theorem diagonal (hn : Tendsto d V atTop) (x y z : ℕ → sections Wave.Layer)
    (h : ∀ n : ℕ, ∃ X : operators Wave.Layer, Wave.On V P X ∧ (∀ i, ‖X.val i‖ ≤ 1) ∧
      ∀ k < n, ‖operator V X (vector V (x k)) - vector V (y k)‖ ≤ error n * ‖vector V (x k)‖ ∧
        ‖star (operator V X) (vector V (x k)) - vector V (z k)‖ ≤ error n * ‖vector V (x k)‖) :
    ∃ X : operators Wave.Layer, Wave.On V P X ∧ (∀ i, ‖X.val i‖ ≤ 1) ∧
      ∀ k, operator V X (vector V (x k)) = vector V (y k) ∧
        star (operator V X) (vector V (x k)) = vector V (z k) := by
  classical
  choose T ht hb he using h
  let R (k : ℕ) := ‖vector V (x k)‖ + 1
  let Good (i : Index) (n : ℕ) : Prop :=
    (∃ hs : P.bits i ⊆ Patch.total i, ∃ M, (T n).val i = Wave.onRegion hs M) ∧
    ∀ k : Fin n, ‖(T n).val i ((x k).val i) - (y k).val i‖ ≤ error n * R k ∧
      ‖(dagger (T n)).val i ((x k).val i) - (z k).val i‖ ≤ error n * R k
  have hg (n : ℕ) : ∀ᶠ i in V, Good i n := by
    refine (ht n).and (eventually_all.mpr fun k => ?_)
    have h₁ := dist_limit V (T n) (x k) (y k)
    have h₂ := dist_limit V (dagger (T n)) (x k) (z k)
    rw [dual] at h₂
    have hh : error n * ‖vector V (x k)‖ < error n * R k :=
      mul_lt_mul_of_pos_left (lt_add_one _) (error_pos n)
    exact (h₁.eventually_le_const ((he n k k.isLt).1.trans_lt hh)).and
      (h₂.eventually_le_const ((he n k k.isLt).2.trans_lt hh))
  let m (i : Index) := Nat.findGreatest (Good i) (d i)
  have hm : Tendsto m V atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [hn.eventually_ge_atTop n,hg n] with i hi hgi
    exact Nat.le_findGreatest (P := Good i) hi hgi
  have hok : ∀ᶠ i in V, Good i (m i) :=
    (hg 0).mono fun _ hi => Nat.findGreatest_spec (Nat.zero_le _) hi
  let X : operators Wave.Layer := ⟨fun i => (T (m i)).val i,1,fun i => hb (m i) i⟩
  refine ⟨X,hok.mono fun _ hi => hi.1,fun i => hb (m i) i,fun k => ?_⟩
  have h₁ := error_limit hm (R k)
  rw [← dual]
  constructor
  · rw [← sub_eq_zero,← norm_eq_zero]
    refine le_antisymm (le_of_tendsto_of_tendsto (dist_limit V X (x k) (y k)) h₁ ?_)
      (norm_nonneg _)
    filter_upwards [hok,hm.eventually_gt_atTop k] with i hi hk
    exact (hi.2 ⟨k,hk⟩).1
  rw [← sub_eq_zero,← norm_eq_zero]
  refine le_antisymm (le_of_tendsto_of_tendsto (dist_limit V (dagger X) (x k) (z k)) h₁ ?_)
    (norm_nonneg _)
  filter_upwards [hok,hm.eventually_gt_atTop k] with i hi hk
  exact (hi.2 ⟨k,hk⟩).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lift
end
