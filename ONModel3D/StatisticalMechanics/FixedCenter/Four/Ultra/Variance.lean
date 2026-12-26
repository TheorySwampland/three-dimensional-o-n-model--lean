module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra.Arrow
import Mathlib.Tactic

/-! The second falling factorial controls directed variance. Apply the
two-term square bound to the centered sum and difference on an edge. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra

open PhaseDiagram Arrow
open Five.Angular (Flow)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J t : E → ℝ}

private theorem desc_two (k : ℕ) :
    ((k.descFactorial 2 : ℕ) : ℝ) = (k : ℝ) ^ 2 - k := by
  cases k with
  | zero => norm_num
  | succ k =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.add_sub_cancel]
    push_cast
    ring

theorem var_arrow (hoff : ∀ e, u e ≠ v e) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (a : E × Bool) :
    cov u v J t (fun m => m a) (fun m => m a) ≤ avg u v J t (fun m => m a) := by
  have h := avg_desc_le hoff hJ t a 2
  simp_rw [desc_two] at h
  rw [avg_sub (moment_arrow_sq u v hJ t a) (moment_arrow u v hJ t a)] at h
  simp only [cov, ← sq]
  linarith only [h]

theorem avg_total (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (k : E) :
    mean u v J t k =
      avg u v J t (fun m => m (k, true)) + avg u v J t (fun m => m (k, false)) := by
  simp only [mean, total, XY.Current.count, Nat.cast_add]
  exact avg_add (moment_arrow u v hJ t _) (moment_arrow u v hJ t _)

theorem avg_net (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (k : E) :
    avg u v J t (fun m => net m k) =
      avg u v J t (fun m => m (k, true)) - avg u v J t (fun m => m (k, false)) := by
  simp only [net, Int.cast_sub, Int.cast_natCast]
  exact avg_sub (moment_arrow u v hJ t _) (moment_arrow u v hJ t _)

theorem hasSum_centered {f : Flow E → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (hf : moment u v J t f) (hs : moment u v J t (fun m => f m ^ 2)) :
    HasSum (fun m => law u v J t m * (f m - avg u v J t f) ^ 2) (cov u v J t f f) := by
  let c := avg u v J t f
  have he := (hs.hasSum.sub (hf.hasSum.mul_right (2 * c))).add
    ((hasSum_law u v hJ t).mul_right (c ^ 2))
  rw [cov]
  simp only [← sq]
  have hh : avg u v J t (fun m => f m ^ 2) - c ^ 2 =
      avg u v J t (fun m => f m ^ 2) - avg u v J t f * (2 * c) + 1 * c ^ 2 := by
    unfold c
    ring
  rw [hh]
  exact he.congr_fun fun m => by unfold c; ring

private theorem var_both (hoff : ∀ e, u e ≠ v e) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ)
    (k : E) {f : Flow E → ℝ} (hf : moment u v J t f)
    (hs : moment u v J t (fun m => f m ^ 2))
    (hl : ∀ m, (f m - avg u v J t f) ^ 2 ≤
      2 * (((m (k, true) : ℝ) - avg u v J t (fun x => x (k, true))) ^ 2 +
        ((m (k, false) : ℝ) - avg u v J t (fun x => x (k, false))) ^ 2)) :
    cov u v J t f f ≤ 2 * mean u v J t k := by
  have hb (b : Bool) := hasSum_centered hJ (moment_arrow u v hJ t (k, b))
    (moment_arrow_sq u v hJ t (k, b))
  rw [avg_total u v hJ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (var_arrow hoff hJ t (k, true)) (var_arrow hoff hJ t (k, false))) zero_le_two)
  refine hasSum_le (fun m => ?_) (hasSum_centered hJ hf hs) (((hb true).add (hb false)).mul_left 2)
  rw [← mul_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hl m) (law_nonneg u v hJ t m)

theorem var_total (hoff : ∀ e, u e ≠ v e) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (k : E) :
    cov u v J t (fun m => total m k) (fun m => total m k) ≤ 2 * mean u v J t k := by
  apply var_both hoff hJ t k (moment_total u v hJ t k) (moment_total_sq u v hJ t k)
  intro m
  rw [← show mean u v J t k = avg u v J t (fun m => total m k) from rfl, avg_total u v hJ]
  simp only [total, XY.Current.count, Nat.cast_add]
  nlinarith only [sq_nonneg (((m (k, true) : ℝ) - avg u v J t (fun x => x (k, true))) -
    ((m (k, false) : ℝ) - avg u v J t (fun x => x (k, false))))]

theorem var_net (hoff : ∀ e, u e ≠ v e) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (k : E) :
    cov u v J t (fun m => net m k) (fun m => net m k) ≤ 2 * mean u v J t k := by
  apply var_both hoff hJ t k (moment_net u v hJ t k) (moment_net_sq u v hJ t k)
  intro m
  rw [avg_net u v hJ]
  simp only [net, Int.cast_sub, Int.cast_natCast]
  nlinarith only [sq_nonneg (((m (k, true) : ℝ) - avg u v J t (fun x => x (k, true))) +
    ((m (k, false) : ℝ) - avg u v J t (fun x => x (k, false))))]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra
