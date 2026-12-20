module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.FixedOperator
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.BlockReading
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Domination
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.SquareBound

/-! Fixed-block exponential estimate in continuity/marginal.md, lines 7–36.
The trace constant is uniform in both blocks. The exponential parameter
is chosen after the blocks are fixed and before the torus grows. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open Filter MeasureTheory StatMech.FrontierA
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {Q : Spin N → ℝ}

theorem exists_fixed_cost (hQ : Continuous Q) (hd : PolynomialField.Dominated β Q) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {a r : ℕ} {A R : Finset Site},
      A.card = isingDyadicSide a ^ 3 → R.card = isingDyadicSide r ^ 3 →
      ∃ t : ℝ, 0 < t ∧ ∀ᶠ k in atTop,
        (∫ η, Real.exp (t * ∑ x, (blockReading A Q (extendPeriod (dyadicProjection k)
            (torusShift x η)) - blockReading R Q (extendPeriod (dyadicProjection k)
            (torusShift x η)))^2) ∂(torusLaw N β (dyadicProjection k)).toMeasure) ≤
          Real.exp ((Fintype.card (DyadicTorus k) : ℝ) *
            (t * (D * ((isingDyadicSide a : ℝ)⁻¹ + (isingDyadicSide r : ℝ)⁻¹)))) := by
  obtain ⟨C, hC, hb⟩ := hd
  obtain ⟨G, hG, hOp⟩ := exists_fixed_operator_bound
  refine ⟨2 * C * G, by positivity, ?_⟩
  intro a r A R hA hR
  have ha : A.Nonempty := Finset.card_pos.mp (hA.symm ▸ pow_pos (isingDyadicSide_pos a) 3)
  have hr : R.Nonempty := Finset.card_pos.mp (hR.symm ▸ pow_pos (isingDyadicSide_pos r) 3)
  obtain ⟨L, hL, he⟩ := hOp hA hR hC
  let t := 1 / (4 * (L + 1))
  have ht : 0 < t := by unfold t; positivity
  have hs : 2 * t * L ≤ 1 / 2 := by
    unfold t
    field_simp
    linarith
  refine ⟨t, ht, ?_⟩
  filter_upwards [he, eventually_injOn_dyadic A, eventually_injOn_dyadic R] with k hk hAk hRk
  obtain ⟨B, hB, hp, hu, hq, htr⟩ := hk
  let π := dyadicProjection k
  let Z := fun (x : DyadicTorus k) (η : PeriodicConfig N (DyadicTorus k)) =>
    blockReading A Q (extendPeriod π (torusShift x η)) -
    blockReading R Q (extendPeriod π (torusShift x η))
  have hz (x) : Continuous (Z x) :=
    ((continuous_blockReading A hQ).sub (continuous_blockReading R hQ)).comp
      ((continuous_extendPeriod N π).comp (continuous_torusShift N x))
  have hm (v : DyadicTorus k → ℝ) :
      (∫ η, Real.exp (∑ x, v x * Z x η) ∂(torusLaw N β π).toMeasure) ≤
        Real.exp (⟪WithLp.toLp 2 v, B (WithLp.toLp 2 v)⟫_ℝ / 2) := by
    rw [hq]
    simp only [Z, π, blockReading_torusShift Q _ hAk, blockReading_torusShift Q _ hRk,
      sum_mul_blockAverage_sub]
    exact hb.zero_mean _ (sum_blockDifference (ha.image _) (hr.image _) v)
  refine (integral_exp_square_le _ hz hB hp hu hm ht.le hs).trans (Real.exp_le_exp.mpr ?_)
  exact (mul_le_mul_of_nonneg_left htr (show 0 ≤ 2 * t by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
