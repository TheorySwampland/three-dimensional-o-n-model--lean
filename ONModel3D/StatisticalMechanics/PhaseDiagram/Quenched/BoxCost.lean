module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.BoxOperator
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.SquareCost
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Box
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Domination

/-! Two block sizes under the true spin marginal, continuity/quenched.md,
lines 60–75. Apply the joint bound to the transpose of the difference
of block averages. Only the size of the larger block enters the entropy term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Quenched

open StatMech.FrontierA Periodic PolynomialField

variable {N : ℕ+} {β C : ℝ} {Q : Spin N → ℝ} {a r k : ℕ}

theorem boxMean_torusShift (Q : Spin N → ℝ) (h : a ≤ k)
    (x : DyadicTorus k) (η : Config N k) :
    boxMean a Q (extendPeriod (dyadicProjection k) (torusShift x η)) =
      blockAverage ((cube a).image (dyadicProjection k)) (Q ∘ η) x := by
  rw [boxMean_extendPeriod _ _ _ (injOn_cube h)]
  simp only [blockAverage,zero_add,Function.comp_apply,torusShift]

theorem integral_exp_box_difference_le (h : Bound β Q C) (har : a ≤ r) (hrk : r ≤ k)
    (v : DyadicTorus k → ℝ) :
    (∫ η, Real.exp (∑ x, v x * (boxMean a Q (extendPeriod (dyadicProjection k) (torusShift x η)) -
        boxMean r Q (extendPeriod (dyadicProjection k) (torusShift x η))))
      ∂(torusLaw N β (dyadicProjection k)).toMeasure) ≤
        Real.exp (C * Infrared.frequencyCost (blockDifference ((cube a).image (dyadicProjection k))
          ((cube r).image (dyadicProjection k)) v) / 2) := by
  simp_rw [boxMean_torusShift Q (har.trans hrk),boxMean_torusShift Q hrk,sum_mul_blockAverage_sub]
  exact h.zero_mean _ (sum_blockDifference (image_cube_nonempty a k) (image_cube_nonempty r k) v)

namespace Perturbation

variable (P : Perturbation N)

private theorem parameter {C m : ℝ} (hC : 0 ≤ C) (hm : 0 < m) :
    0 < (4 * (C+1) * (6*m)^2)⁻¹ ∧
      2 * (4 * (C+1) * (6*m)^2)⁻¹ * (C * (6*m)^2) ≤ 1 / 2 := by
  refine ⟨by positivity,?_⟩
  field_simp
  linarith

theorem exists_box_cost (x : ℝ) (hc : Continuous Q) (hd : Dominated β Q) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ {a r k : ℕ}, a ≤ r → r ≤ k →
      ∀ {s : ℝ} (hs : Valid s P.c),
        (∫ σ, (boxMean a Q σ - boxMean r Q σ)^2
          ∂(P.state β (dyadicProjection k) hs x).toMeasure) ≤
          A / isingDyadicSide a + D * (s * (isingDyadicSide r : ℝ)^2) := by
  obtain ⟨C,hC,h⟩ := hd
  obtain ⟨G,hG,hg⟩ := exists_box_operator_bound
  obtain ⟨B,hB,hlin,hmark⟩ := P.exists_bounds x
  have hsum : 0 ≤ ∑ j, P.c j := Finset.sum_nonneg fun j _ => P.coeff j
  refine ⟨2*C*G,288*B*(1 + ∑ j, P.c j)*(C+1),by positivity,by positivity,?_⟩
  intro a r k har hrk s hs
  obtain ⟨M,hm,hp,hu,hq,htr⟩ := hg har hrk hC
  let F := fun σ => boxMean a Q σ - boxMean r Q σ
  have hf : Continuous F := (continuous_boxMean a hc).sub (continuous_boxMean r hc)
  let π := dyadicProjection k
  have hr : 0 < (isingDyadicSide r : ℝ) := by exact_mod_cast isingDyadicSide_pos r
  obtain ⟨ht,ht'⟩ := parameter hC hr
  have he := P.integral_square_mixture_le β π hs hlin hmark
    (F := fun η => F (extendPeriod π η)) (hf.comp (continuous_extendPeriod N π))
    hm hp hu (fun v => by rw [hq]; exact integral_exp_box_difference_le h har hrk v) ht ht'
  rw [state,integral_periodLaw _ _ (F := fun σ => (F σ)^2) (hf.pow 2)]
  refine he.trans (add_le_add ?_ ?_)
  · have hn : 0 < (Fintype.card (DyadicTorus k) : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hn]
    exact (mul_le_mul_of_nonneg_left htr (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  · rw [div_inv_eq_mul]
    exact le_of_eq (by ring)

end Perturbation

end Quenched

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
