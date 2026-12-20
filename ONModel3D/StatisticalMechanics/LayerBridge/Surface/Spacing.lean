module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Rate
import Mathlib.Tactic.FinCases

/-! Use the same separation parameter for the three rows and each of the
two distances in the surface estimate, os/vector/surface.md, lines 12–40. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter MeasureTheory
open scoped Topology
open PhaseDiagram LayerChain Separation Strip

variable {N : ℕ+} {i j : Fin N} {k : Fin 3} {β : ℝ}

theorem spaced_windows (h : ProjectionRate i j β k) (hij : i ≠ j) (hN : 2 ≤ N.val)
    (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ᶠ L : ℕ in atTop,
      let μ := isotropicState N β
      let r := 100*w
      let D := slab k L 0 w
      let S := slab k L 0 (w+1)
      (∀ x ∈ face k L, Patch.cell w x ⊆ D) ∧ face k L ⊆ S ∧
        TripleLower k (face k L) 0 (1+r) ((2*r:ℕ)+2) μ
          ((wiredAngles hij β D).update hij μ) (ε * (face k L).card) ∧
        PairUpper k (face k L) 0 ((2*r:ℕ)+2) μ
          ((freeAngles i j β S).update hij μ) (ε * (face k L).card) ∧
        PairUpper k (face k L) 0 (1+r) μ
          ((freeAngles i j β S).update hij μ) (ε * (face k L).card) := by
  have hl : Tendsto (fun n => torusState N β (dyadicProjection n)) atTop
      (𝓝 (isotropicState N β)) :=
    tendsto_periodic_of_two_le hN hβ tendsto_const_nhds eventually_injOn_dyadic
  have hδ : 0 < ε/3 := by positivity
  filter_upwards [eventually_gt_atTop 0, h _ hδ,
    (tendsto_gradient_cost β).eventually_lt_const hδ] with w hw hw' hw''
  filter_upwards [eventually_ge_atTop (8*w), hw'] with L hL hL'
  have hcost := mul_le_mul_of_nonneg_right hw''.le (Nat.cast_nonneg (α := ℝ) (face k L).card)
  have pair (c : ℤ) (hc : (16:ℤ)*w < c) :
      PairUpper k (face k L) 0 c (isotropicState N β)
        ((freeAngles i j β (slab k L 0 (w+1))).update hij (isotropicState N β))
        (ε * (face k L).card) := by
    refine PairUpper.limit hl
      (((freeAngles i j β (slab k L 0 (w+1))).continuous_update hij).continuousAt.tendsto.comp hl) ?_
    let t : Fin 2 → ℤ := ![0,c]
    have hd : ∀ b d, b ≠ d → (16:ℤ)*w < |t b - t d| := by
      intro b d hbd
      fin_cases b <;> fin_cases d <;> simp [t, lt_abs] at hbd ⊢ <;> omega
    filter_upwards [eventually_dyadic_chart k t hw hL hd,
      hL' (Fin 2) (by decide) t] with n hn hp
    refine pair_upper_mono (pair_upper hij hβ.le hn (hp hn)) ?_
    unfold error
    linarith only [hcost, mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) (face k L).card)]
  refine ⟨?_, face_slab _ _ _, ?_, pair _ (by omega), pair _ (by omega)⟩
  · intro x hx
    exact cell_subset_slab k L 0 w (by rw [← slab_zero]; exact face_slab _ _ _ hx)
  · refine TripleLower.limit hl
      (((wiredAngles hij β (slab k L 0 w)).continuous_update hij).continuousAt.tendsto.comp hl) ?_
    let t : Fin 3 → ℤ := ![0,1+(↑(100*w) : ℤ),(↑(2*(100*w)):ℤ)+2]
    filter_upwards [eventually_dyadic_chart k t hw hL (triple_times hw),
      hL' (Fin 3) (by decide) t] with n hn hp
    refine triple_lower_mono (triple_lower hij hβ.le hn (hp hn)) ?_
    unfold error
    linarith only [hcost]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
