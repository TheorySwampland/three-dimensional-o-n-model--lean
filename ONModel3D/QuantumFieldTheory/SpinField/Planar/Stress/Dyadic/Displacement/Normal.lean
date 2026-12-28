module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Square
public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Moment

/-!
# Heat decay of the normal first difference
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open QFTInfra.LatticeMaximalCorrelation (Normal shift mem_shift)
open StatisticalMechanics.Stiffness.Continuity (pair_moments)

abbrev I := Set.Icc (0:ℝ) 1

/-- Reflecting the support to the high side gives a single interval
moment measure for all later parallel mirror planes. -/
theorem moments (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X) {h : ℕ} (hr : r ≤ h) :
    ∃ m : FiniteMeasure I, ∀ j : ℕ,
      (∫ t, (t:ℝ)^j ∂m.toMeasure) = axis.reflectedCov ν.toMeasure (2 * h + j) X := by
  have hm := (Threshold.reflected hν).1
  have ht : IsLocalL2 ν.toMeasure (axis.mirror 0 '' (box r : Set Site)) (axis.reflect 0 X) :=
    hX.pullback (axis.mirror_preserving hm 0)
  have hsub : axis.mirror 0 '' (box r : Set Site) ⊆ {x | -(2 * h : ℤ) ≤ axis.ht x} := by
    rintro _ ⟨x, hx, rfl⟩
    change -(2 * h : ℤ) ≤ axis.ht (axis.mirror 0 x)
    rw [Normal.ht_mirror, axis, Normal.axis_ht]
    have := coord_le hx 2
    omega
  obtain ⟨m, he⟩ := pair_moments axis hm ((box r).finite_toSet.image _) hsub ht
  refine ⟨m, fun j => ?_⟩
  rw [he]
  change axis.reflectedCov ν.toMeasure (-(2 * h : ℤ) - j) (axis.reflect 0 X) = _
  rw [Normal.reflectedCov_reflect_zero axis hm _ hX.memLp]
  congr 1
  omega

theorem increment_mean (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X) (u : Site) :
    (∫ σ, incr u X σ ∂ν.toMeasure) = 0 := by
  have h := (mem_shift (Threshold.reflected hν).1 u hX.memLp).integrable (by norm_num)
  simp only [incr, Pi.sub_apply]
  rw [integral_sub h (hX.memLp.integrable (by norm_num)), shift_mean hν hX.measurable, sub_self]

theorem square_increment (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X)
    (hs : r < s) :
    mirror ν (incr (step 2) X) s ^ 2 =
      axis.reflectedCov ν.toMeasure (2 * s - 2) X + axis.reflectedCov ν.toMeasure (2 * s) X -
      2 * axis.reflectedCov ν.toMeasure (2 * s - 1) X := by
  rw [square hν (hX.difference hν 2) hs, increment_mean hν hX, zero_pow (by decide : 2 ≠ 0), add_zero]
  simpa only [Nat.cast_one, one_smul, mul_one, axis, Normal.axis_v, step] using
    axis.reflectedCov_incr (Threshold.reflected hν).1 (2 * s) 1 hX.memLp

private theorem heat (x : I) (d : ℕ) :
    x.val ^ d * (1 - x.val) ≤ 1 / ((d : ℝ) + 1) := by
  have hg : ((d : ℝ) + 1) * x.val ^ d ≤ ∑ i ∈ Finset.range (d+1), x.val ^ i := by
    have hg := Finset.sum_le_sum (s := Finset.range (d+1)) (f := fun _ => x.val ^ d)
      (g := fun i => x.val ^ i) fun i hi =>
        pow_le_pow_of_le_one x.property.1 x.property.2 (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using hg
  rw [le_div_iff₀ (by positivity),mul_comm,←mul_assoc]
  refine (mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr x.property.2)).trans ?_
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg x.property.1 _)

theorem heat_square_le (m : FiniteMeasure I) (d : ℕ) :
    (∫ t, (t:ℝ)^(2*d) ∂m.toMeasure) + (∫ t, (t:ℝ)^(2*d+2) ∂m.toMeasure) -
      2 * (∫ t, (t:ℝ)^(2*d+1) ∂m.toMeasure) ≤
        (1 / ((d : ℝ) + 1))^2 * (∫ t, (t:ℝ)^0 ∂m.toMeasure) := by
  have hi (j : ℕ) : Integrable (fun t : I => (t:ℝ)^j) m.toMeasure :=
    (continuous_subtypeVal.pow j).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_add (hi _) (hi _), ← integral_const_mul, ← integral_const_mul]
  erw [← integral_sub ((hi _).add (hi _)) ((hi _).const_mul _)]
  apply integral_mono (((hi _).add (hi _)).sub ((hi _).const_mul _)) ((hi _).const_mul _)
  intro t
  simp only [Pi.sub_apply, Pi.add_apply, pow_zero, mul_one]
  have h := pow_le_pow_left₀ (mul_nonneg (pow_nonneg t.property.1 d)
    (sub_nonneg.mpr t.property.2)) (heat t d) 2
  convert h using 1
  ring

/-- One normal step consumes the reciprocal of the reserved distance. -/
theorem normal (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X)
    {h : ℕ} (hr : r ≤ h) (hs : h < s) :
    mirror ν (incr (step 2) X) s ≤ (1 / ((s-h : ℕ) : ℝ)) * mirror ν X h := by
  obtain ⟨m, hm⟩ := moments hν hX hr
  let d := s - h - 1
  have he : s = h + (d+1) := by dsimp [d]; omega
  have hc := heat_square_le m d
  rw [hm, hm, hm, hm, Nat.cast_zero, add_zero,
    show 2 * (h : ℤ) + ↑(2*d) = 2 * s - 2 by omega,
    show 2 * (h : ℤ) + ↑(2*d+2) = 2 * s by omega,
    show 2 * (h : ℤ) + ↑(2*d+1) = 2 * s - 1 by omega] at hc
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (mirror_nonneg ..))
  rw [square_increment hν hX (by omega),mul_pow,square hν hX hr,
    show s - h = d + 1 by omega, Nat.cast_add, Nat.cast_one]
  exact hc.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
