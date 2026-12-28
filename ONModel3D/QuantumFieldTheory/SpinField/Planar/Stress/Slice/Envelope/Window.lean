module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Envelope

/-! # Row costs for a shrinking observation ball -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open QFTInfra.Foundation MeasureTheory

open Insertion Metric
namespace TwoPointRow

variable {p t : ℝ} {n N : ℕ}

private theorem power_ball (ht : 0 < t) (ht' : t ≤ 1)
    {q : ℝ} (hq : q ≤ p) (x : Point 2) :
    volume.real (closedBall x t) * t^(-q) ≤
      volume.real (closedBall (0 : Point 2) 1) * t^(3-p) := by
  have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  rw [Measure.addHaar_real_closedBall' volume x ht.le, hdim, mul_comm (t ^ 3), mul_assoc,
    ← Real.rpow_natCast t 3, ← Real.rpow_add ht]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  apply Real.rpow_le_rpow_of_exponent_ge ht ht'
  push_cast
  linarith

/-- A ball of radius `t` costs only `t^(3-p)` per row, uniformly in its
center and in the locations of the magnetic pair and the later vertices. -/
theorem ball_cost (hp : 0 < p) (ht : 0 < t) (ht' : t ≤ 1) (x : Point 2) :
    rowCost (p/2) t (closedBall x t) ≤
      rowCost (p/2) 1 (closedBall (0 : Point 2) 1) * t^(3-p) := by
  have hv := power_ball ht ht' (q := 0) hp.le x
  rw [neg_zero, Real.rpow_zero, mul_one] at hv
  have hs (q : ℝ) (hq : q ≤ p) :
      volume.real (closedBall x t) * t^(-q) + t^(3-q) * radialMass q ≤
        (volume.real (closedBall (0 : Point 2) 1) + radialMass q) * t^(3-p) := by
    rw [add_mul, mul_comm (radialMass q)]
    exact add_le_add (power_ball ht ht' hq x) (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge ht ht' (by linarith)) (radialMass_nonneg _))
  simp only [rowCost, Real.one_rpow, mul_one, one_mul, show 2*(p/2) = p by ring]
  rw [add_mul, add_mul]
  exact add_le_add (add_le_add hv (hs _ (by linarith))) (hs p le_rfl)

/-- The same constant works for a free spectator and for a spectator
localized at scale `t`. The auxiliary ball need not lie inside `L`. -/
theorem window_bound (hp : 0 < p) (hp' : p < 3) (N : ℕ)
    {L : Set (Point 2)} (hL : volume L ≠ ⊤) :
    ∃ D : ℝ, 0 < D ∧ ∀ (v x : Point 2) (k : ℕ), k ≤ N → ∀ y : Config 2 k,
      (∫ u in L, row p v x y u) ≤ D ∧ ∀ (t : ℝ), 0 < t →
        (∫ u in closedBall x t, row p v x y u ∂volume.restrict L) ≤ D * t^(3-p) := by
  let C := (2:ℝ)^p * (((N+2:ℕ):ℝ)+2)
  let D := max 1 (max (C * rowCost (p/2) 1 L)
    (C * rowCost (p/2) 1 (closedBall (0 : Point 2) 1)))
  have hD : 0 < D := one_pos.trans_le (le_max_left _ _)
  have : IsFiniteMeasure ((volume : Measure (Point 2)).restrict L) :=
    isFiniteMeasure_restrict.mpr hL
  refine ⟨D, hD, fun v x k hk y => ?_⟩
  have hC : (2:ℝ)^p * (((k+2:ℕ):ℝ)+2) ≤ C := by
    unfold C
    gcongr
  have hc := rowControl (Δ := p/2) (half_pos hp) (by linarith) hL one_pos
  obtain ⟨hi, hb⟩ := row_control hp hc v x y
  have hu := hb.trans ((mul_le_mul_of_nonneg_right hC hc.nonneg).trans
    ((le_max_left _ _).trans (show _ ≤ D from le_max_right _ _)))
  refine ⟨hu, fun t ht => ?_⟩
  have hpos (u : Point 2) : 0 ≤ row p v x y u := by unfold row; positivity
  by_cases ht' : t ≤ 1
  · have htL : volume (closedBall x t) ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
    have : IsFiniteMeasure ((volume : Measure (Point 2)).restrict (closedBall x t)) :=
      isFiniteMeasure_restrict.mpr htL
    have hc' := rowControl (Δ := p/2) (half_pos hp) (by linarith) htL ht
    obtain ⟨hi', hb'⟩ := row_control hp hc' v x y
    refine (integral_mono_measure (Measure.restrict_mono Set.Subset.rfl Measure.restrict_le_self)
      (ae_of_all _ hpos) hi').trans (hb'.trans ?_)
    refine (mul_le_mul hC (ball_cost hp ht ht' x) hc'.nonneg (by unfold C; positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (Real.rpow_nonneg ht.le _)
  · exact (setIntegral_le_integral hi (ae_of_all _ hpos)).trans (hu.trans
      (le_mul_of_one_le_right hD.le (Real.one_le_rpow (le_of_not_ge ht') (by linarith))))

end TwoPointRow


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
