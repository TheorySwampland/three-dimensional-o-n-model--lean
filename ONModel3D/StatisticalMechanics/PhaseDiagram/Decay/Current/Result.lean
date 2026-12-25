module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Peak
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Iterate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Record
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.LabelLimit

/-! The pointwise lower bound of the second charge at every boundary state and
the density of its wide records, non-gaussianity/twoplane/current.md (1), from
the lower bound of the normal angular current, ward/peak.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current

open MeasureTheory ProbabilityTheory Filter
open QuantumFieldTheory.SpinField.Critical.Cut (cross continuous_cross)
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 cov_shift)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- The normal angular current, ward/peak.md (1), second line. -/
theorem flow_lower (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    ∃ c > 0, ∃ C > 0, ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      c * (R:ℝ)^(-4:ℤ) * Real.exp (-C * Real.sqrt (Real.log R * Real.log (Real.log R))) ≤
        flow i j ν R := by
  obtain ⟨c,hc,hl⟩ := axial_lower hN h i j
  obtain ⟨c',hc',T₀,hp⟩ := peak hN h hij
  exact iterate hc hc' hl (fun _ _ _ hm => axial_antitone h i j hm)
    (fun _ _ hm hn => flow_antitone h hij hm hn) hp

/-- The second charge is a reflected square of a one-site observable. -/
theorem second_pair (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) :
    charge i j 2 ν (axis R) =
      8 * (Normal.axis 0).pair ν.toMeasure 0 (cross i j 0 0) (cross i j 0 0) R := by
  have hR := (signed h).1
  have hl := cross_local ν i j 0 0
  have hm : (Normal.axis 0).mirror (0-(R:ℤ)) 0 = -axis R := by
    funext l
    by_cases hl : l = 0
    · subst l; simp [Normal.mirror, axis]
    · simp [Normal.mirror, axis, hl]
  have he : (fun σ : SpinConfiguration N => cross i j 0 0 (σ ∘ (Normal.axis 0).mirror (0-(R:ℤ)))) =
      cross i j (-axis R) (-axis R) := by
    funext σ
    simp only [cross, Function.comp_apply, hm]
  rw [charge_two (signed h).2.1 hij, Normal.pair, he,
    ← cov_shift hR (axis R) hl.memLp (cross_local ν i j _ _).memLp]
  have hz : QFTInfra.LatticeMaximalCorrelation.shift (axis R) (cross i j (-axis R) (-axis R)) =
      cross i j (0:Site) 0 := by
    change cross i j (axis R + -axis R) (axis R + -axis R) = _
    rw [add_neg_cancel]
  have hx : QFTInfra.LatticeMaximalCorrelation.shift (axis R) (cross i j (0:Site) 0) =
      cross i j (axis R) (axis R) := by
    change cross i j (axis R + 0) (axis R + 0) = _
    rw [add_zero]
  rw [hz, hx, covariance_mean (continuous_cross i j _ _) (continuous_cross i j _ _)
    (cross_mean h hij _ _)]
  congr 1
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [read_cons, read_nil, cross]
  ring

theorem second_nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) :
    0 ≤ charge i j 2 ν (axis R) := by
  rw [second_pair h hij]
  exact mul_nonneg (by norm_num) ((Normal.axis 0).pair_nonneg (signed h).1 (Set.toFinite _)
    (by rintro x (rfl | rfl) <;> simp) (cross_local ν i j 0 0) R)

theorem double_antitone (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    Antitone (double i j ν) := fun m n hmn => by
  refine Real.sqrt_le_sqrt ?_
  rw [second_pair h hij, second_pair h hij]
  exact mul_le_mul_of_nonneg_left ((Normal.axis 0).pair_antitone (signed h).1 (Set.toFinite _)
    (by rintro x (rfl | rfl) <;> simp) (cross_local ν i j 0 0) hmn) (by norm_num)

/-- The pointwise lower bound, twoplane/current.md (1). -/
theorem double_lower (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    ∃ c > 0, ∃ C > 0, ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      c * (R:ℝ)^(-2:ℤ) * Real.exp (-C * Real.sqrt (Real.log R * Real.log (Real.log R))) ≤
        double i j ν R := by
  obtain ⟨c,hc,C,hC,R₀,hf⟩ := flow_lower hN h hij
  obtain ⟨K,hK,hl⟩ := flow_le hij hN h
  refine ⟨Real.sqrt (c/K),by positivity,C/2,by positivity,R₀,fun R hR => ?_⟩
  set s := Real.sqrt (Real.log R * Real.log (Real.log R))
  have h1 := (hf R hR).trans ((le_abs_self _).trans (hl R))
  have h2 : (Real.sqrt (c/K) * (R:ℝ)^(-2:ℤ) * Real.exp (-(C/2)*s))^2 =
      c * (R:ℝ)^(-4:ℤ) * Real.exp (-C*s) / K := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul, ← zpow_natCast,
      ← zpow_mul]
    rw [show ((-2:ℤ) * ((2:ℕ):ℤ)) = -4 by norm_num,
      show ((2:ℕ):ℝ) * (-(C/2)*s) = -C*s by push_cast; ring]
    ring
  refine Real.le_sqrt_of_sq_le ?_
  rw [h2, div_le_iff₀ hK, mul_comm (charge i j 2 ν (axis R))]
  exact h1

theorem double_pos (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) :
    0 < double i j ν R := by
  obtain ⟨c,hc,C,-,R₀,hl⟩ := double_lower hN h hij
  have hR : (0:ℝ) < (max R (max R₀ 1) : ℕ) := by
    exact_mod_cast (le_max_right _ _).trans' (le_max_right R₀ 1)
  exact ((by positivity : (0:ℝ) < _).trans_le
    (hl _ ((le_max_left _ _).trans (le_max_right _ _)))).trans_le
    (double_antitone h hij (le_max_left R _))

/-- The density of the dyadic wide records. -/
theorem record_density (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    {ρ : ℝ} (hρ : 2 < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((ρ-2)/ρ - ε) * n ≤ (count (double i j ν) ρ n : ℝ) :=
  density (fun _ _ _ hm => double_antitone h hij hm) (fun _ => Real.sqrt_nonneg _)
    (double_lower hN h hij) hρ hε

/-- There are arbitrarily late dyadic wide records. -/
theorem record_infinite (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    {ρ : ℝ} (hρ : 2 < ρ) : {n | Record (double i j ν) ρ n}.Infinite :=
  infinite (fun _ _ _ hm => double_antitone h hij hm) (fun _ => Real.sqrt_nonneg _)
    (double_lower hN h hij) hρ

theorem exists_record (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    {ρ : ℝ} (hρ : 2 < ρ) (n : ℕ) : ∃ m ≥ n, Record (double i j ν) ρ m := by
  obtain ⟨m,hm,hn⟩ := (record_infinite hN h hij hρ).exists_gt n
  exact ⟨m,hn.le,hm⟩

/-- Records in the logarithmic form. -/
theorem record_log (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (ρ : ℝ) (n : ℕ) : Record (double i j ν) ρ n ↔ ∀ l ≤ n,
      Real.logb 2 (double i j ν (2^l)) + ρ*l ≤ Real.logb 2 (double i j ν (2^n)) + ρ*n := by
  refine forall₂_congr fun l _ => ?_
  have hp (m : ℕ) : Real.logb 2 (double i j ν (2^m)) + ρ*m =
      Real.logb 2 ((2:ℝ)^(ρ*m) * double i j ν (2^m)) := by
    rw [Real.logb_mul (by positivity) (double_pos hN h hij _).ne',
      Real.logb_rpow (by norm_num) (by norm_num), add_comm]
  have hq (m : ℕ) : 0 < (2:ℝ)^(ρ*m) * double i j ν (2^m) :=
    mul_pos (by positivity) (double_pos hN h hij _)
  rw [hp, hp, Real.logb_le_logb (by norm_num) (hq l) (hq n)]

/-- A dyadic wide record is comparable with all smaller radii. -/
theorem record_wide (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {ρ : ℝ} (hρ : 2 < ρ)
    {n : ℕ} (hr : Record (double i j ν) ρ n) :
    IsRecord (double i j ν) ρ ((2:ℝ)^ρ) (2^n) :=
  wide (fun _ _ _ hm => double_antitone h hij hm) (fun _ => Real.sqrt_nonneg _) hρ hr

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current
end
