module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.BasePrice.Displacement
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Density

/-! Only the incident edges can contribute to the exchange cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.BasePrice

open Finset Four.Stream
open scoped InnerProductSpace

variable {N : ℕ+} {V E : Type} [DecidableEq V] [DecidableEq E]
  {C δ : ℝ} (G : Graph N V E)

variable [Fintype E]

theorem exchange_le (hd : Fill.Degree G) (C δ θ : ℝ) (neg : Bool)
    (j : Spot.Site V E) (q : Base N V E) :
    G.H q.1 ≤ 12*G.β + G.H (Spot.move G C δ θ neg j q).1 := by
  let f (σ : V → Spin N) (e : E) := G.β * ⟪(σ (G.u e)).val, (σ (G.v e)).val⟫_ℝ
  have ha (σ : V → Spin N) (e : E) : |f σ e| ≤ G.β := by
    unfold f
    rw [abs_mul, abs_of_pos G.pos]
    refine mul_le_of_le_one_right G.pos.le ?_
    simpa only [norm_eq_of_mem_sphere, mul_one] using
      abs_real_inner_le_norm (σ (G.u e)).val (σ (G.v e)).val
  have he (e : E) : f q.1 e ≤ (if e ∈ Spot.localEdge G j then 2*G.β else 0)
      + f (Spot.move G C δ θ neg j q).1 e := by
    by_cases h : e ∈ Spot.localEdge G j
    · rw [ite_eq_left h]
      linarith only [(abs_le.mp (ha q.1 e)).2,
        (abs_le.mp (ha (Spot.move G C δ θ neg j q).1 e)).1]
    obtain ⟨hu,ht⟩ := not_or.mp (mt (Spot.mem_edge G).mpr h)
    obtain ⟨hv,_⟩ := not_or.mp ht
    simp only [ite_eq_right h, zero_add, f, fixed_spin G C δ θ neg j q hu,
      fixed_spin G C δ θ neg j q hv, le_refl]
  refine (sum_le_sum (s := univ) fun e _ => he e).trans ?_
  rw [sum_add_distrib, sum_ite_mem univ (Spot.localEdge G j) (fun _ => 2*G.β),
    univ_inter, sum_const, nsmul_eq_mul]
  have hc : ((Spot.localEdge G j).card : ℝ) ≤ 6 := by exact_mod_cast Spot.edge_card hd j
  refine add_le_add ?_ le_rfl
  linarith only [mul_le_mul_of_nonneg_right hc G.pos.le]

variable [Fintype V]

theorem spin_le (hd : Fill.Degree G) (C δ θ : ℝ) (neg : Bool)
    (j : Spot.Site V E) (q : Base N V E) :
    Fill.spinWeight G q.1 ≤ Real.exp (12*G.β) *
      Fill.spinWeight G (Spot.move G C δ θ neg j q).1 := by
  rw [Fill.spinWeight, Fill.spinWeight, ← mul_div_assoc, ← Real.exp_add]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (exchange_le G hd C δ θ neg j q))
    (LeeYang.partition_pos G.continuous_H).le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.BasePrice
end
