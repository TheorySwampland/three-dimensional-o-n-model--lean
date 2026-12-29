module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Quantitative dyadic tails and the scale interval containing a positive
argument. Both results also hold after a finite shift of the index. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor

open Filter
open scoped Topology

theorem dyadic_limit {p N : ℕ} (hp : 0 < p) {D : ℝ} (hD : 0 ≤ D) {a : ℕ → ℝ}
    (h : ∀ n, |a (n+1)-a n| ≤ D*((1/2:ℝ)^(n+N))^p) :
    ∃ A : ℝ, ∀ n, |a n-A| ≤ (2*D)*((1/2:ℝ)^(n+N))^p := by
  let g := (1/2:ℝ)^p
  have hg₀ : 0 ≤ g := by positivity
  have hg : g ≤ 1/2 := by
    change (1/2:ℝ)^p ≤ 1/2
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [pow_succ']
    exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have hg₁ : g < 1 := hg.trans_lt (by norm_num)
  have hsum : Summable (fun j : ℕ => g^j) := summable_geometric_of_lt_one hg₀ hg₁
  have hstep (n j : ℕ) :
      dist (a (j+n)) (a (j+1+n)) ≤ (D*((1/2:ℝ)^(n+N))^p)*g^j := by
    rw [Real.dist_eq,abs_sub_comm,Nat.add_right_comm j 1 n]
    refine (h (j+n)).trans_eq ?_
    rw [Nat.add_assoc, pow_add, mul_pow]
    simp only [g, ← pow_mul, Nat.mul_comm j p]
    ring
  have hc : CauchySeq a := cauchySeq_of_dist_le_of_summable _ (by simpa using hstep 0)
    (hsum.mul_left (D*((1/2:ℝ)^N)^p))
  obtain ⟨A,hA⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨A,fun n => ?_⟩
  have ht := dist_le_tsum_of_dist_le_of_tendsto₀ _ (hstep n) (hsum.mul_left _)
    (hA.comp (tendsto_add_atTop_nat n))
  simp only [zero_add, Real.dist_eq, tsum_mul_left, tsum_geometric_of_lt_one hg₀ hg₁] at ht
  have htail : (1-g)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ (sub_pos.mpr hg₁)]
    linarith only [hg]
  exact ht.trans ((mul_le_mul_of_nonneg_left htail (by positivity)).trans_eq (by ring))

theorem dyadic_window {m N : ℕ} (hm : 0 < m) {s : ℝ}
    (hs : 0 < s) (h₀ : s ≤ ((1/2:ℝ)^N)^m) :
    ∃ n : ℕ, ((1/2:ℝ)^(n+1+N))^m ≤ s ∧ s ≤ ((1/2:ℝ)^(n+N))^m := by
  classical
  let t (n : ℕ) := ((1/2:ℝ)^(n+N))^m
  have hz : Tendsto t atTop (𝓝 0) := by
    simpa only [t,Function.comp_apply,zero_pow hm.ne'] using
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).comp (tendsto_add_atTop_nat N)).pow m)
  have he : ∃ n, t n < s := (hz.eventually_lt_const hs).exists
  let n := Nat.find he
  have hn : t n < s := Nat.find_spec he
  have hn₀ : 0 < n := Nat.pos_of_ne_zero fun hn' => by
    rw [hn'] at hn
    exact (not_lt_of_ge h₀) (by simpa only [t,zero_add] using hn)
  refine ⟨n-1, ?_, le_of_not_gt (Nat.find_min he (Nat.sub_lt hn₀ Nat.one_pos))⟩
  rw [Nat.sub_add_cancel hn₀]
  exact hn.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor
end
