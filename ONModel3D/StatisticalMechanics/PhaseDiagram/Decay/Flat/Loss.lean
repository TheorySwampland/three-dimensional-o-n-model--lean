module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Rigid
import Mathlib.Tactic.Linarith

/-! Compactness of the dyadic field limits turns the two alternatives of a
scaling limit into the one-step losses (5) of xy/endpoint.md. The argument holds for every number of components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat

open Filter MeasureTheory
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.Critical
open QuantumFieldTheory.SpinField.NonGaussian (Mesh.Input)
open QuantumFieldTheory.SpinField.NonGaussian.Budget (dyadicLog)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The negative fourth cumulant of the window at the radius `2 ^ j`. -/
def quartic (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (j : ℕ) : ℝ :=
  3 * reading hg plateau j ^ 2 -
    ∫ σ, (latticeField (varianceUnit ν hg) (mesh j) σ (componentTest 0 plateau)) ^ 4 ∂ν.toMeasure

theorem wide_ne_zero : wide ≠ 0 := by
  intro he
  have h : plateau ((1 / 2 : ℝ) • (0 : QFTInfra.Foundation.Point 2)) = 0 := by
    rw [← wide_apply, he]
    rfl
  rw [smul_zero, plateau_one (by simp)] at h
  exact one_ne_zero h

/-- Every sequence of radii has a subsequence with positive limits of both
variances. The larger one is at most quadratic, and equality is Gaussian. -/
theorem exists_reading_limit (hi : Mesh.Input ν) (h₀ : magnetization ν = 0)
    (hX : Tendsto (susceptibility ν) atTop atTop) {m : ℕ → ℕ} (hm : StrictMono m) :
    ∃ (k : ℕ → ℕ) (p q r : ℝ), StrictMono k ∧ 0 < p ∧ 0 < q ∧ q ≤ 32 * p ∧
      Tendsto (fun j => reading hi.positive.twoPoint_nonneg plateau (m (k j))) atTop (𝓝 p) ∧
      Tendsto (fun j => reading hi.positive.twoPoint_nonneg wide (m (k j))) atTop (𝓝 q) ∧
      Tendsto (fun j => quartic hi.positive.twoPoint_nonneg (m (k j))) atTop (𝓝 r) ∧
      (32 * p ≤ q → r = 0) := by
  have hg := hi.positive.twoPoint_nonneg
  obtain ⟨k, μ, S, hk, hl, hs, ho, hn⟩ := exists_limit hi hm
  have hF := isLatticeField (N := N) (varianceUnit ν hg)
  have hk' := (hm.comp hk).tendsto_atTop
  have hle := variance_wide_le hi h₀ hX hk' hl hs ho
  have hp := hF.power_tendsto hl (componentTest 0 plateau) 2
  refine ⟨k, _, _, _, hk, hn.2 0 plateau plateau_ne_zero, hn.2 0 wide wide_ne_zero, hle, hp,
    hF.power_tendsto hl (componentTest 0 wide) 2,
    ((hp.pow 2).const_mul 3).sub (hF.power_tendsto hl (componentTest 0 plateau) 4),
    fun h => ?_⟩
  rw [fourth_of_flat hi h₀ hX hk' hl hs ho h hn, sub_self]

private theorem step_limit (hi : Mesh.Input ν) {l : ℕ → ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h₁ : Tendsto (fun j => reading hi.positive.twoPoint_nonneg plateau (l j)) atTop (𝓝 p))
    (h₂ : Tendsto (fun j => reading hi.positive.twoPoint_nonneg wide (l j)) atTop (𝓝 q)) :
    Tendsto (fun j => loss hi.positive.twoPoint_nonneg (l j + 1) -
      loss hi.positive.twoPoint_nonneg (l j)) atTop
      (𝓝 (5 + Real.logb 2 p - Real.logb 2 q)) := by
  simp only [loss_step hi]
  exact ((h₁.logb hp.ne').const_add 5).sub (h₂.logb hq.ne')

private theorem log_thirtytwo {p : ℝ} (hp : 0 < p) :
    Real.logb 2 (32 * p) = 5 + Real.logb 2 p := by
  rw [Real.logb_mul (by norm_num) hp.ne', show (32 : ℝ) = 2 ^ 5 by norm_num,
    NonGaussian.Budget.logb_two_pow]
  norm_num

variable (hi : Mesh.Input ν) (h₀ : magnetization ν = 0)
  (hX : Tendsto (susceptibility ν) atTop atTop)

include h₀ hX

/-- The loss differs from the box sums by a bounded amount. -/
theorem loss_close : ∃ C : ℝ, ∀ n : ℕ, |loss hi.positive.twoPoint_nonneg n -
    (2 * n - dyadicLog (susceptibility ν) n)| ≤ C := by
  by_contra! h
  have hb (n : ℕ) : ∃ᶠ j in atTop, (n : ℝ) <
      |loss hi.positive.twoPoint_nonneg j - (2 * j - dyadicLog (susceptibility ν) j)| := by
    refine frequently_atTop.mpr fun J => ?_
    by_contra! hn
    let I := Finset.range (J + 1)
    obtain ⟨i, _, hi'⟩ := I.exists_max_image (fun j =>
      |loss hi.positive.twoPoint_nonneg j - (2 * j - dyadicLog (susceptibility ν) j)|)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    obtain ⟨j, hj⟩ := h (max n
      |loss hi.positive.twoPoint_nonneg i - (2 * i - dyadicLog (susceptibility ν) i)|)
    rcases le_total J j with hl | hl
    · exact ((le_max_left _ _).trans_lt hj).not_ge (hn j hl)
    · exact ((le_max_right _ _).trans_lt hj).not_ge
        (hi' j (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)))
  obtain ⟨m, hm, hm'⟩ := extraction_forall_of_frequently hb
  obtain ⟨k, p, q, r, hk, hp, _, _, h₁, _⟩ := exists_reading_limit hi h₀ hX hm
  have hc := (h₁.logb (b := 2) hp.ne').abs
  obtain ⟨n, hn⟩ := exists_nat_gt (|Real.logb 2 p| + 1)
  obtain ⟨j, hj, hj'⟩ := ((hc.eventually (gt_mem_nhds (lt_add_one _))).and
    (eventually_ge_atTop n)).exists
  have hd := hm' (k j)
  rw [show loss hi.positive.twoPoint_nonneg (m (k j)) -
    (2 * (m (k j) : ℕ) - dyadicLog (susceptibility ν) (m (k j))) =
      -Real.logb 2 (reading hi.positive.twoPoint_nonneg plateau (m (k j))) by
        unfold loss; ring, abs_neg] at hd
  have hnj : (n : ℝ) ≤ k j := by exact_mod_cast hj'.trans (hk.le_apply)
  linarith only [hd, hj, hn, hnj]

/-- No step gains more than an arbitrarily small amount. -/
theorem drift {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop,
    -ε ≤ loss hi.positive.twoPoint_nonneg (j + 1) - loss hi.positive.twoPoint_nonneg j := by
  by_contra h
  obtain ⟨m, hm, hm'⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  obtain ⟨k, p, q, r, _, hp, hq, hle, h₁, h₂, _⟩ := exists_reading_limit hi h₀ hX hm
  have ht := le_of_tendsto (step_limit hi hp hq h₁ h₂)
    (Eventually.of_forall fun j => (not_le.mp (hm' (k j))).le)
  have hl := Real.logb_le_logb_of_le one_lt_two hq hle
  rw [log_thirtytwo hp] at hl
  linarith only [ht, hl, hε]

/-- A step with a non-negligible fourth cumulant loses a fixed amount. -/
theorem gain {ζ : ℝ} (hζ : 0 < ζ) : ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop,
    ζ ≤ quartic hi.positive.twoPoint_nonneg j →
      r ≤ loss hi.positive.twoPoint_nonneg (j + 1) - loss hi.positive.twoPoint_nonneg j := by
  by_contra! h
  have hb (n : ℕ) : ∃ᶠ j in atTop, ζ ≤ quartic hi.positive.twoPoint_nonneg j ∧
      loss hi.positive.twoPoint_nonneg (j + 1) - loss hi.positive.twoPoint_nonneg j <
        1 / ((n : ℝ) + 1) := by
    have hf := h (1 / ((n : ℝ) + 1)) (by positivity)
    simpa only [not_eventually, Classical.not_imp, not_le] using hf
  obtain ⟨m, hm, hm'⟩ := extraction_forall_of_frequently hb
  obtain ⟨k, p, q, r, hk, hp, hq, _, h₁, h₂, h₃, hz⟩ := exists_reading_limit hi h₀ hX hm
  have ht := le_of_tendsto_of_tendsto' (step_limit hi hp hq h₁ h₂)
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk.tendsto_atTop)
    (fun j => (hm' (k j)).2.le)
  have hle : 32 * p ≤ q := by
    refine (Real.logb_le_logb one_lt_two (by positivity) hq).mp ?_
    rw [log_thirtytwo hp]
    linarith only [ht]
  have hr := ge_of_tendsto' h₃ fun j => (hm' (k j)).1
  rw [hz hle] at hr
  exact hr.not_gt hζ

/-- Along radii with vanishing one-step loss every field limit is the massless
Gaussian field, in the units of the variance. -/
theorem flat_limit {m : ℕ → ℕ} (hm : StrictMono m)
    (hf : Tendsto (fun n => loss hi.positive.twoPoint_nonneg (m n + 1) -
      loss hi.positive.twoPoint_nonneg (m n)) atTop (𝓝 0))
    {μ : FieldLaw N} {S : MomentFamily N}
    (hl : HasFieldLimit atTop (fun k => ν.map
      (latticeField (varianceUnit ν hi.positive.twoPoint_nonneg) (mesh (m k)))) μ)
    (hs : RepresentsMoments μ S) (ho : QFTInfra.OsterwalderSchraderAxiom.IsOSMultiplet S)
    (hd : IsNondegenerate μ) :
    (∀ f : SpinTest N, ProbabilityTheory.IsGaussian (μ.toMeasure.map (fun ω => ω f))) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ (b : SpinSpace N) (u v : RealTest), HasCompactSupport (⇑u) →
      HasCompactSupport (⇑v) →
      (∫ ω, ω (OrderedPhase.directionTest b u) * ω (OrderedPhase.directionTest b v) ∂μ.toMeasure) =
        ‖b‖ ^ 2 * (c * OrderedPhase.newtonPair u v) := by
  have hF := isLatticeField (N := N) (varianceUnit ν hi.positive.twoPoint_nonneg)
  have hp := hd.2 0 plateau plateau_ne_zero
  have hq := hd.2 0 wide wide_ne_zero
  have ht := tendsto_nhds_unique hf (step_limit hi hp hq
    (hF.power_tendsto hl (componentTest 0 plateau) 2) (hF.power_tendsto hl (componentTest 0 wide) 2))
  have he : 32 * (∫ ω, (ω (componentTest 0 plateau)) ^ 2 ∂μ.toMeasure) ≤
      ∫ ω, (ω (componentTest 0 wide)) ^ 2 ∂μ.toMeasure := by
    refine (Real.logb_le_logb one_lt_two (by positivity) hq).mp ?_
    rw [log_thirtytwo hp]
    linarith only [ht]
  refine ⟨gaussian_of_flat hi h₀ hX hm.tendsto_atTop hl hs ho he, ?_⟩
  obtain ⟨c, hc, hn⟩ := newton_of_flat hi h₀ hX hm.tendsto_atTop hl hs ho he
  refine ⟨c, hc.lt_of_ne ?_, hn⟩
  rintro rfl
  have h := hn (EuclideanSpace.single 0 1) plateau plateau
    plateauBump.hasCompactSupport plateauBump.hasCompactSupport
  rw [zero_mul, mul_zero] at h
  simp only [sq] at hp
  exact hp.ne' h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat
end
