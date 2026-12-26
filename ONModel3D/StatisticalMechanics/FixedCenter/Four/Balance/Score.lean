module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance.Square
import Mathlib.Tactic

/-! On the supported law, the linear part of the Gaussian test is the
innovation with its large-count contribution removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance

open MeasureTheory Four.Stream Finset

private theorem score_le {ι : Type} [Fintype ι] {Δ : ℝ} (hΔ : 0 < Δ)
    (u y : Mesh.State ι) {M : ℝ} (hu : (∑ i, u i ^ 2) ≤ 4*M) (c : ℝ) :
    c * (∑ i, u i * y i) - 2 * c ^ 2 * Δ * M ≤ Mesh.score Δ (c • u) y := by
  simp only [Mesh.score,Pi.smul_apply,smul_eq_mul,mul_pow,mul_assoc,sum_sub_distrib,
    ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ c^2 * Δ by positivity)]

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {b K R : ℝ} {n : ℕ} (w : Difference.Window b K R) (G : Graph N V E) (a : E → ℝ)

def score (b c : ℝ) (rev : Bool) (j : Fin (2*n)) (ω : World N V E (2*n)) :=
  Mesh.score (Ito.size b n) (test G a b c rev j ω.1 (Mesh.X ω.2 (node rev j)))
    (Mesh.innovation rev j ω.2)

variable (hn : 0 < n) (rev : Bool) {j : Fin (2*n)} (hj : j ∈ Ito.later n)
    {ω : World N V E (2*n)} (hω : ω ∈ box N V E (2*n) K R)
include w hn hω

theorem probe_dot (hj : j ∈ Ito.later n) :
    let k := node rev j
    let s := Ito.time b n k
    (∑ d, probe G a b s rev (now ω k) d * Mesh.innovation rev j ω.2 d) =
      orientation rev * (dot G a b rev j ω - ∑ i, largeTerm G a b rev j i ω) := by
  intro k s
  have hs := node_time w.hb hn hj rev
  have hz := snapshot_mem hω (node_le rev j)
  dsimp only [dot, s,k]
  rw [Flow.sum_index, Flow.sum_index (fun d => field G a rev (Ito.time b n (node rev j))
    (now ω (node rev j)) d * Mesh.innovation rev j ω.2 d), ← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [probe_other,field_other,zero_mul,add_zero,probe_eq G a w hs hz,largeTerm,
    Fin.sum_univ_two]
  by_cases hu : Difference.U G a (Ito.time b n (node rev j)) (now ω (node rev j)) i ≤ b⁻¹
  · rw [ite_eq_left hu, ite_eq_left hu, ite_eq_right (not_lt.mpr hu)]
    ring
  rw [ite_eq_right hu, ite_eq_right hu, ite_eq_left (lt_of_not_ge hu)]
  ring

theorem score_one (hj : j ∈ Ito.later n) (c : ℝ) :
    c * (orientation rev * (dot G a b rev j ω - ∑ i, largeTerm G a b rev j i ω)) -
      2 * c ^ 2 * Ito.size b n * charge G a b (node rev j) ω ≤
        score G a b c rev j ω := by
  have hs := node_time w.hb hn hj rev
  have hz := snapshot_mem hω (node_le rev j)
  rw [← probe_dot w G a hn rev hω hj,score,test,ite_eq_left hj]
  exact score_le (Ito.size_pos w.hb hn) _ _ (probe_total w G a hs hz rev) c

theorem score_sum (c : ℝ) :
    c * moderate G a b rev ω - 2 * c ^ 2 * Ito.size b n * bill G a b rev ω ≤
      ∑ j ∈ Ito.later n, score G a b c rev j ω := by
  unfold moderate noise tail bill
  rw [← sum_sub_distrib,mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun j hj => score_one w G a hn rev hω hj c

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance
end
