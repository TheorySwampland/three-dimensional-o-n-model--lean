module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order.Degree
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
/-! Estimate a Taylor tail uniformly as the underlying insertion varies with the parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order

open Finset
open scoped Classical

open Filter Metric
open scoped Topology

variable {E G : Type} [NormedAddCommGroup E] [NormedAddCommGroup G]
    {k l : ℕ} {f : ℝ → E} {C : ℝ}


variable [NormedSpace ℝ E] [NormedSpace ℝ G] [CompleteSpace G] {K : ℝ}

theorem tail (S : FormalMultilinearSeries ℝ E G) (hk : 0 ≤ K)
    (ho : ∀ i < k, S i = 0) (hb : ∀ i, ‖S i‖ ≤ K^i)
    (x : E) (hx : K*‖x‖ ≤ 1/2) :
    ‖S.sum x‖ ≤ (K*‖x‖)^k * 2 := by
  let f := fun i => S i (fun _ => x)
  have he (i) : ‖f i‖ ≤ (K * ‖x‖)^i := by
    rw [mul_pow]
    refine ((S i).le_opNorm _).trans ?_
    rw [prod_const,card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hb i) (by positivity)
  have hs : Summable f :=
    Summable.of_norm_bounded hasSum_geometric_two.summable fun i =>
      (he i).trans (pow_le_pow_left₀ (by positivity) hx _)
  change ‖∑' i, f i‖ ≤ _
  rw [← hs.sum_add_tsum_nat_add k,sum_eq_zero (fun i hi => by
    simp only [f,ho _ (mem_range.mp hi),_root_.zero_apply]),zero_add]
  refine tsum_of_norm_bounded (hasSum_geometric_two.mul_left ((K*‖x‖)^k)) fun i => ?_
  refine (he _).trans ?_
  rw [pow_add,mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx _) (by positivity)

theorem input_order (S : ℝ → FormalMultilinearSeries ℝ E G) (hk : 0 ≤ K)
    (ho : ∀ t i, i < k → S t i = 0) (hb : ∀ t i, ‖S t i‖ ≤ K^i)
    (h : AtLeast 1 f) : AtLeast k (fun t => (S t).sum (f t)) := by
  obtain ⟨C,hC,h⟩ := h
  have ht : Tendsto (fun t : ℝ => K*(C*‖t‖)) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_norm.tendsto (0:ℝ)).const_mul C).const_mul K
  refine ⟨(K*C)^k*2,by positivity,?_⟩
  filter_upwards [h,ht.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with t hf ht
  rw [pow_one] at hf
  have he := mul_le_mul_of_nonneg_left hf hk
  refine (tail (S t) hk (ho t) (hb t) (f t) (he.trans ht)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he k) zero_le_two).trans_eq ?_
  rw [← mul_assoc,mul_pow,mul_right_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order
end
