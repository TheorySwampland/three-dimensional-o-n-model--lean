module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Finite
public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Periodic
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Window
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Limit

/-! Pass to the infinite-volume reference for a fixed section before sending
the separation to infinity, os/vector/bridge.md, lines 21–61.
Use a common pair of plane axes for every projected window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram LayerChain Separation
variable {N : ℕ+} {i j : Fin N} {k : Fin 3} {β : ℝ}

/-- Only an arbitrarily small per-site comparison for the projected sites is
needed. The size of the periodic torus may depend on the fixed windows. -/
def ProjectionRate (i j : Fin N) (β : ℝ) (k : Fin 3) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ w : ℕ in atTop, ∀ᶠ L : ℕ in atTop,
    ∀ (K : Type) [Fintype K] [Nonempty K], Fintype.card K ≤ 3 →
      ∀ t : K → ℤ, ∀ᶠ n : ℕ in atTop, Chart (dyadicProjection n) k L w t →
        Projects i j β (dyadicProjection n) k L w t (ε * (face k L).card)

theorem projectionRate_two (β : ℝ) (k : Fin 3) : ProjectionRate (N := 2) 0 1 β k := by
  intro ε hε
  filter_upwards with w
  filter_upwards with L
  intro K _ _ _ t
  filter_upwards with n
  intro _ F hf hd
  have he := projects_two β (dyadicProjection n) k L w t F hf hd
  simp only [neg_zero,Real.exp_zero,one_mul] at he
  have hv : 0 ≤ ∏ b, ∫ σ, F b (project 0 1 σ) ∂(torusLaw 2 β (dyadicProjection n)).toMeasure :=
    Finset.prod_nonneg fun b _ => integral_nonneg fun _ => hf b _
  have hp : 0 ≤ ε * (face k L).card := by positivity
  exact ⟨(mul_le_of_le_one_left hv (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp))).trans he.1,
    he.2.trans (le_mul_of_one_le_left hv (Real.one_le_exp_iff.mpr hp))⟩

theorem ProjectionRate.windows (h : ProjectionRate i j β k) (hij : i ≠ j)
    (hN : 2 ≤ N.val) (hβ : 0 < β) : Windows hij β k (isotropicState N β) := by
  intro ε hε
  have hl : Tendsto (fun n => torusState N β (dyadicProjection n)) atTop
      (𝓝 (isotropicState N β)) :=
    tendsto_periodic_of_two_le hN hβ tendsto_const_nhds eventually_injOn_dyadic
  have hδ : 0 < ε/3 := by positivity
  filter_upwards [eventually_gt_atTop 0,h _ hδ,
    (tendsto_gradient_cost β).eventually_lt_const hδ] with w hw hw' hw''
  refine ⟨100*w,?_⟩
  filter_upwards [eventually_ge_atTop (8*w),hw'] with L hL hL'
  refine ⟨0,slab k L 0 w,slab k L 0 (w+1),?_,face_slab _ _ _,?_,?_⟩
  · intro x hx
    exact cell_subset_slab k L 0 w (by rw [← slab_zero]; exact face_slab _ _ _ hx)
  · refine TripleLower.limit hl
      (((wiredAngles hij β (slab k L 0 w)).continuous_update hij).continuousAt.tendsto.comp hl) ?_
    let t : Fin 3 → ℤ := ![0,1+(↑(100*w) : ℤ),(↑(2*(100*w)):ℤ)+2]
    filter_upwards [eventually_dyadic_chart k t hw hL (triple_times hw),
      hL' (Fin 3) (by decide) t] with n hn hp
    have hu := triple_lower hij hβ.le hn (hp hn)
    simp only [zero_add]
    refine triple_lower_mono hu ?_
    unfold error
    linarith only [mul_le_mul_of_nonneg_right hw''.le (Nat.cast_nonneg (α := ℝ) (face k L).card)]
  · refine PairUpper.limit hl
      (((freeAngles i j β (slab k L 0 (w+1))).continuous_update hij).continuousAt.tendsto.comp hl) ?_
    let t : Fin 2 → ℤ := ![0,(↑(2*(100*w)):ℤ)+2]
    filter_upwards [eventually_dyadic_chart k t hw hL (pair_times hw),
      hL' (Fin 2) (by decide) t] with n hn hp
    have hu := pair_upper hij hβ.le hn (hp hn)
    simp only [zero_add]
    refine pair_upper_mono hu ?_
    unfold error
    linarith only [mul_le_mul_of_nonneg_right hw''.le (Nat.cast_nonneg (α := ℝ) (face k L).card),
      mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) (face k L).card)]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end
