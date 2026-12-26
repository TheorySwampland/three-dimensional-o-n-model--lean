module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.BasePrice.Displacement
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.BasePrice.Gaussian

/-! The Gaussian charge is paid only on the two coordinates of each
incident edge, at most twelve coordinates altogether. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.BasePrice

open Finset Four.Stream
open scoped InnerProductSpace

variable {N : ℕ+} {V E : Type} [DecidableEq V] [DecidableEq E]
  {C δ : ℝ} (G : Graph N V E)

variable [Fintype E]

theorem likelihood_le (h : Spot.Allow C δ)
    (θ : ℝ) (neg : Bool) (j : Spot.Site V E) (q : Base N V E)
    (hr : Spot.level G C j (Rotation.turn G θ q) ≤ Spot.size C)
    (hb : ∀ e ∈ Spot.localEdge G j, Fill.InBall C q.2 e) (l : Center E) :
    Fill.likelihood G.β (G.μ q.1 l) (q.2 l) ≤
      Real.exp (if l ∈ Fill.centers (Spot.localEdge G j) then 22+2*G.β else 0) *
      Fill.likelihood G.β (G.μ (Spot.move G C δ θ neg j q).1 l) ((Spot.move G C δ θ neg j q).2 l) := by
  by_cases he : l.1 ∈ Spot.localEdge G j
  · rw [ite_eq_left ((Fill.mem_centers l).mpr he)]
    have hc := hb _ he
    refine gaussian G.pos (Outside.mean_le G _ _) ?_ (mean_sub G h θ neg j q hr l)
      (center_sub G h θ neg j q hr l hc)
    rw [← sq_le_sq₀ (norm_nonneg _) (zero_le_one.trans h.one)]
    obtain ⟨e,p⟩ := l
    change ‖q.2 (e,true)‖^2 + ‖q.2 (e,false)‖^2 ≤ C^2 at hc
    cases p
    · exact (le_add_of_nonneg_left (sq_nonneg _)).trans hc
    · exact (le_add_of_nonneg_right (sq_nonneg _)).trans hc
  obtain ⟨hu,ht⟩ := not_or.mp (mt (Spot.mem_edge G).mpr he)
  obtain ⟨hv,hc⟩ := not_or.mp ht
  rw [ite_eq_right (mt (Fill.mem_centers l).mp he), Real.exp_zero, one_mul,
    fixed_center G C δ θ neg j q hc]
  simp only [Graph.μ, Graph.A, fixed_spin G C δ θ neg j q hu,
    fixed_spin G C δ θ neg j q hv, le_refl]

theorem product_le (h : Spot.Allow C δ) (hd : Fill.Degree G)
    (θ : ℝ) (neg : Bool) (j : Spot.Site V E) (q : Base N V E)
    (hr : Spot.level G C j (Rotation.turn G θ q) ≤ Spot.size C)
    (hb : ∀ e ∈ Spot.localEdge G j, Fill.InBall C q.2 e) :
    (∏ l, Fill.likelihood G.β (G.μ q.1 l) (q.2 l)) ≤ Real.exp (12*(22+2*G.β)) *
      (∏ l, Fill.likelihood G.β (G.μ (Spot.move G C δ θ neg j q).1 l)
        ((Spot.move G C δ θ neg j q).2 l)) := by
  have hp := prod_le_prod₀ (s := univ)
    (fun l _ => (Fill.likelihood_pos G.pos (G.μ q.1 l) (q.2 l)).le)
    (fun l _ => likelihood_le G h θ neg j q hr hb l)
  rw [prod_mul_distrib, ← Real.exp_sum,
    sum_ite_mem univ (Fill.centers (Spot.localEdge G j)) (fun _ => 22+2*G.β), univ_inter,
    sum_const, nsmul_eq_mul, Fill.card_centers] at hp
  refine hp.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (prod_nonneg fun _ _ => (Fill.likelihood_pos G.pos _ _).le))
  have hb' := G.pos
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (show 2 * (Spot.localEdge G j).card ≤ 12 from
    Nat.mul_le_mul_left 2 (Spot.edge_card hd j))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.BasePrice
end
