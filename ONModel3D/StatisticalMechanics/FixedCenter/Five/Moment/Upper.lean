module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Projection

/-! A small total radius confines the four coordinates to a box with side
`2 * √t`. The remaining coordinates stay in the unit cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open MeasureTheory Metric Set

variable {ι : Type} [Fintype ι] {S : Finset ι}

theorem selected_volume_le (hS : S.card = 4) {t : ℝ} (ht : 0 < t) :
    volume.real ((selected S ⁻¹' Iic t) ∩ closedBall 0 1) ≤
      2 ^ Fintype.card ι * t ^ 2 := by
  classical
  let u (i : ι) : ℝ := if i ∈ S then √t else 1
  have hu (i) : 0 ≤ u i := by unfold u; split <;> positivity
  have hs : selected S ⁻¹' Iic t ∩ closedBall 0 1 ⊆
      (WithLp.ofLp (p := 2) ⁻¹' Icc (-u) u) := by
    intro x hx
    have hb (i : ι) : |x i| ≤ u i := by
      by_cases hi : i ∈ S
      · rw [show u i = √t from ite_eq_left hi]
        apply Real.le_sqrt_of_sq_le
        rw [sq_abs]
        exact (Finset.single_le_sum (f := fun j => (x j) ^ 2) (fun _ _ => sq_nonneg _) hi).trans hx.1
      · rw [show u i = 1 from ite_eq_right hi, ← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le x i).trans (by simpa [Metric.mem_closedBall] using hx.2)
    exact ⟨fun i => (abs_le.mp (hb i)).1, fun i => (abs_le.mp (hb i)).2⟩
  have hv := PiLp.volume_preserving_ofLp ι
  have hm : NullMeasurableSet (Icc (-u) u) volume := measurableSet_Icc.nullMeasurableSet
  refine (measureReal_mono hs (by rw [hv.measure_preimage hm]; exact
    (isCompact_Icc.measure_lt_top).ne)).trans_eq ?_
  rw [hv.measureReal_preimage hm, measureReal_def,
    Real.volume_Icc_pi_toReal (show -u ≤ u from fun i => neg_le_self (hu i))]
  have he (i : ι) : u i - (-u) i = 2 * u i := by rw [Pi.neg_apply]; ring
  simp only [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hprod : (∏ i, u i) = t ^ 2 := by
    rw [show (∏ i, u i) = ∏ _i ∈ S, √t from Finset.prod_ite_mem_eq S (fun _ => √t),
      Finset.prod_const, hS, show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt ht.le]
  rw [hprod]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
