module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Final.Definition

/-! Multiplying a shift by a scalar at least one increases the angular
partition. This follows from the exponential family at fixed radii and
the minimum at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Final

open Filter MeasureTheory LeeYang PhaseDiagram
open Four.Stream (Graph)
open Large (prismMap uniform side torusGain)
open Moderate.Coupling (Distinct)
open Five.Closure (p slack scale)
open Five.Exchange (Cost)
open scoped Topology

variable {N : ℕ+} {a b c d i j : Fin N} {β t Δ : ℝ} {m n M l : ℕ}

variable {V E : Type} {v : E → ℝ}

theorem abs_double (hv : ∀ e, |v e| ≤ t) (hl : scale l t ≤ 1) (e : E) :
    |2 * (2^l * v e)| ≤ 1 := by
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by positivity : (0:ℝ) < 2^l)]
  refine le_trans ?_ hl
  calc
    _ ≤ 2 * (2^l * t) := by gcongr; exact hv e
    _ ≤ p * (2 * (2^l * t)) := le_mul_of_one_le_left
      (by have := (abs_nonneg _).trans (hv e); positivity) Five.Closure.p_gt.le
    _ = scale l t := by unfold scale; ring

theorem abs_single (hv : ∀ e, |v e| ≤ t) (hl : scale l t ≤ 1) (e : E) :
    |2^l * v e| ≤ 1 := by
  have h := abs_double hv hl e
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith only [h]

open Five.Angular (current term Z Flow)
open Moderate.Exchange (tableRatio)

theorem exp_affine {r : ℝ} (hr : 1 ≤ r) (x : ℝ) :
    r * Real.exp x ≤ Real.exp (r*x) + (r-1) := by
  have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (r*x-x)) (Real.exp_pos x).le
  have h₀ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, sub_add_cancel] at h₁
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h₀
  linarith only [h₁, mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hr)]

variable [Fintype E]

theorem current_mul (s : E → ℝ) (r : ℝ) (m : Flow E) :
    current (fun e => r * s e) m = r * current s m := by
  rw [current, current, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold Five.Angular.bias
  split <;> ring

variable [Fintype V]

theorem ratio_le (u v : E → V) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (s : E → ℝ) {w : V → ℝ} (hw : 0 ≤ w) {r : ℝ} (hr : 1 ≤ r) :
    tableRatio u v J s w ≤ tableRatio u v J (fun e => r * s e) w := by
  classical
  have he := hasSum_le (hf := (Five.Angular.hasSum_term u v J s hw).mul_left r)
    (hg := (Five.Angular.hasSum_term u v J (fun e => r * s e) hw).add
      ((Five.Angular.hasSum_term u v J 0 hw).mul_left (r-1))) (fun m => by
    have hn : 0 ≤ term u v J 0 w m := mul_nonneg (Arrow.atom_nonneg u v hJ _ _)
      (Finset.prod_nonneg fun i _ => pow_nonneg (hw i) _)
    rw [Five.Angular.term_tilt _ _ _ s, Five.Angular.term_tilt _ _ _ (fun e => r * s e),
      current_mul, mul_left_comm r, mul_comm (r-1), ← mul_add]
    exact mul_le_mul_of_nonneg_left (exp_affine hr _) hn)
  have hp := Moderate.Coupling.tableSum_pos (u := u) (v := v) (J := J) w
  have hz : Z u v J 0 w ≤ Z u v J s w := by
    rw [Five.Angular.Z_zero, Z]
    exact le_mul_of_one_le_right hp.le (Moderate.Exchange.one_le_tableRatio hJ _ _)
  refine le_of_mul_le_mul_left ?_ hp
  change Z u v J s w ≤ Z u v J (fun e => r * s e) w
  linarith only [he, mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hr)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Final
end
