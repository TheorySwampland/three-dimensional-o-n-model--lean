module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Regular
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Regular
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Remote
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Rest.Response

/-! The profiles at all scales under quadratic growth of the susceptibility: the ordinary
two-point function has the order of the inverse distance, every large radius is a record of
the second charge, and the second charge grows at most like the ordinary one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Filter MeasureTheory
open Growth (envelope)
open Tensor (point)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The constants of the profiles. The exponent `5 / 4` is below `3 / 2`. -/
structure IsProfile (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (A B C : ℝ)
    (R₀ : ℕ) : Prop where
  pos : 0 < A ∧ 0 < B ∧ 0 < C
  lower : ∀ t : ℕ, 1 ≤ t → A / t ≤ axial i j ν t
  upper : ∀ t : ℕ, 1 ≤ t → axial i j ν t ≤ B / t
  record : ∀ R : ℕ, R₀ ≤ R → 1 ≤ R ∧ envelope i j ν (5 / 4) R ≤ C * double i j ν R
  ratio : ∀ r R : ℕ, R₀ ≤ R → 1 ≤ r → r ≤ R →
    axial i j ν r * double i j ν R ≤ C * (axial i j ν R * envelope i j ν (5 / 4) r)

theorem exists_profile (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) : ∃ (A B C : ℝ) (R₀ : ℕ), IsProfile i j ν A B C R₀ := by
  obtain ⟨⟨a, ha, hl⟩, hn, hw, -⟩ := Frame.frame hN h hij hq
  obtain ⟨n₀, h₀⟩ := eventually_atTop.mp ((hl.eventually (lt_mem_nhds (half_lt_self ha))).and
    (hl.eventually (gt_mem_nhds (by linarith : a < 2 * a))))
  obtain ⟨C₀, R₁, h₁⟩ := Chain.regular hN h hij ⟨hn, hw⟩ (5 / 4) (by norm_num)
  obtain ⟨C₁, hC₁, h₂⟩ := Leg.amplitude_ratio h hij (by norm_num : (0:ℝ) ≤ 5 / 4) (by norm_num) C₀
  have hpos := Growth.axial_pos h hij
  have hanti := Growth.axial_anti h hij
  have hone (t : ℕ) : axial i j ν t ≤ 1 :=
    (le_abs_self _).trans (Growth.abs_charge_le_one hij h.stationary 1 _)
  refine ⟨min (a / 2) (axial i j ν n₀), max (2 * a) (n₀ + 1), max C₀ 0 + C₁ + 1, max R₁ 1,
    ⟨lt_min (half_pos ha) (hpos _), lt_max_of_lt_left (by positivity), by positivity⟩,
    fun t ht => ?_, fun t ht => ?_, fun R hR => ⟨(le_max_right _ _).trans hR, ?_⟩,
    fun r R hR hr hrR => ?_⟩
  · have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
    rw [div_le_iff₀ (by positivity)]
    rcases le_total n₀ t with h3 | h3
    · have := (h₀ t h3).1
      exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans ((hanti h3).trans (le_mul_of_one_le_right (hpos t).le ht'))
  · have ht' : (0:ℝ) < t := by exact_mod_cast ht
    rw [le_div_iff₀ ht']
    rcases le_total n₀ t with h3 | h3
    · have := (h₀ t h3).2
      exact (by linarith : axial i j ν t * t ≤ 2 * a).trans (le_max_left _ _)
    · have h4 : (t:ℝ) ≤ n₀ := by exact_mod_cast h3
      exact (mul_le_of_le_one_left ht'.le (hone t)).trans
        ((by linarith : (t:ℝ) ≤ n₀ + 1).trans (le_max_right _ _))
  · have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
    have h3 := (Growth.record_iff hR1).mp (h₁ R ((le_max_left _ _).trans hR))
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    linarith [le_max_left C₀ 0]
  · have hR1 : R₁ ≤ R := (le_max_left _ _).trans hR
    refine (h₂ r R hr hrR (h₁ R hR1)).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · linarith [le_max_right C₀ 0]
    · exact mul_nonneg (hpos R).le ((Growth.profile h hij).envelope_pos hr).le

/-- Two scales of one fourth. -/
theorem IsProfile.quarter {A B C : ℝ} {R₀ : ℕ} (p : IsProfile i j ν A B C R₀)
    (hone : axial i j ν 0 ≤ 1) {t : ℕ} (ht : 1 ≤ t) :
    axial i j ν (t / 4) ≤ (8 * B + 3) / A * axial i j ν t := by
  obtain ⟨hA, hB, -⟩ := p.pos
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have h1 := p.lower t ht
  have h2 : (8 * B + 3) / t ≤ (8 * B + 3) / A * axial i j ν t := by
    calc (8 * B + 3) / t = (8 * B + 3) / A * (A / t) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  refine le_trans ?_ h2
  rw [le_div_iff₀ ht']
  rcases Nat.eq_zero_or_pos (t / 4) with h3 | h3
  · have h4 : (t:ℝ) ≤ 3 := by exact_mod_cast (by omega : t ≤ 3)
    rw [h3]
    nlinarith
  · have h4 := p.upper (t / 4) h3
    have h5 : (0:ℝ) < ((t / 4 : ℕ) : ℝ) := by exact_mod_cast h3
    have h6 : (t:ℝ) ≤ 8 * ((t / 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : t ≤ 8 * (t / 4))
    rw [le_div_iff₀ h5] at h4
    nlinarith [Nat.cast_nonneg (α := ℝ) (t / 4), mul_nonneg hB.le h5.le,
      mul_le_mul_of_nonneg_left h6 (nonneg_of_mul_nonneg_left (a := axial i j ν (t / 4)) (b := 1)
        (by nlinarith [p.lower (t / 4) h3, div_pos hA h5]) one_pos)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
