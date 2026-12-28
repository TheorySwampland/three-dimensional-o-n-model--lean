module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Simultaneous realization of all finite-order expansions. A term at
degree k is kept once its excess order gives a summable geometric bound.
For fixed k and a fixed term the cutoff is eventually inactive. This
works also for speeds which vanish at some visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {w : ι → ℝ}
    {p : ℕ → Family ι E F}

def clipped (p : ℕ → Family ι E F) (w : ι → ℝ) (k : ℕ) (s : ι) (m : ℕ) : E [×k]→L[ℝ] F :=
  if k < m ∧ (1/2 : ℝ) ^ m * ‖w s‖ ^ (m-k-1) < ‖p m s k‖ then 0 else p m s k

def realize (p : ℕ → Family ι E F) (w : ι → ℝ) : Family ι E F :=
  fun s k => ∑' m, clipped p w k s m

def finiteSum (p : ℕ → Family ι E F) (m : ℕ) : Family ι E F :=
  fun s k => ∑ i ∈ range m, p i s k

theorem clipped_eq (hp : ∀ m, Order l w m (p m)) (hw : Tendsto w l (𝓝 0)) (k m : ℕ) :
    ∀ᶠ s in l, clipped p w k s m = p m s k := by
  obtain ⟨C, _, hc⟩ := (hp m k).exists_pos
  have hz : Tendsto (fun s => C * ‖w s‖) l (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using hw.norm.const_mul C
  filter_upwards [hc.bound, hz.eventually_le_const (show 0 < (1/2 : ℝ) ^ m by positivity)]
    with s hs hs'
  apply ite_eq_right
  rintro ⟨h, hlt⟩
  rw [norm_pow, show m-k = m-k-1+1 by omega, pow_succ, mul_comm (‖w s‖ ^ (m-k-1)),
    ← mul_assoc] at hs
  exact hlt.not_ge (hs.trans (mul_le_mul_of_nonneg_right hs' (by positivity)))

theorem clipped_norm {s : ι} {k m N : ℕ} (h : ‖w s‖ ≤ 1) (hm : k+N < m) (i : ℕ) :
    ‖clipped p w k s (i+m)‖ ≤ (1/2 : ℝ)^i * ‖w s ^ N‖ := by
  unfold clipped
  split
  · rw [norm_zero]
    positivity
  next hn =>
    have he : ‖p (i+m) s k‖ ≤ (1/2 : ℝ) ^ (i+m) * ‖w s‖ ^ (i+m-k-1) :=
      le_of_not_gt fun hlt => hn ⟨by omega, hlt⟩
    rw [norm_pow]
    exact he.trans (mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.le_add_right _ _)) (pow_le_pow_of_le_one (norm_nonneg _) h (by omega))
      (by positivity) (by positivity))

/-- A single representative has all the prescribed asymptotic orders. -/
theorem realize_bound [CompleteSpace F] (hp : ∀ m, Order l w m (p m))
    (hw : Tendsto w l (𝓝 0)) (k N : ℕ) :
    ∀ᶠ m in atTop, (fun s => realize p w s k - finiteSum p m s k) =O[l] fun s => w s ^ N := by
  filter_upwards [eventually_gt_atTop (k+N)] with m hm
  have he : ∀ᶠ s in l, ∀ i ∈ range m, clipped p w k s i = p i s k :=
    (eventually_all_finset _).mpr fun i _ => clipped_eq hp hw k i
  refine IsBigO.of_bound 2 ?_
  filter_upwards [he, hw.norm.eventually_le_const (show ‖(0 : ℝ)‖ < 1 by simp)] with s hs hu
  have hg := summable_geometric_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
  have ht := hg.mul_right ‖w s ^ N‖
  have hi := Summable.of_nonneg_of_le (fun i => norm_nonneg _)
    (clipped_norm (p := p) hu hm) ht
  have hf : Summable (clipped p w k s) := (summable_nat_add_iff m).mp hi.of_norm
  rw [realize, ← hf.sum_add_tsum_nat_add m, finiteSum, sum_congr rfl hs, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hi).trans ((hi.tsum_le_tsum (clipped_norm hu hm) ht).trans_eq ?_)
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant
end
