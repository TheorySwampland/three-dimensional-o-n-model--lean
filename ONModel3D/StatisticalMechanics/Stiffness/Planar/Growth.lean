module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Planar.Cumulant

/-! Subquadratic growth of the susceptibility at every planar temperature with
zero magnetization. Quadratic growth would force Wick factorization of the box
field, while the records of a Wick field grow with exponent at most `7/4`.
The two-point function on a coordinate axis then decays faster than `1/t`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open Filter MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian
open scoped Topology

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- One radius with a large ratio propagates inward to every smaller radius. -/
theorem quadratic_of_not_tendsto {X : ℕ → ℝ} {K : ℝ} (hK : 0 < K) (hX : ∀ n, 0 ≤ X n)
    (hs : ∀ n m : ℕ, 0 < n → n ≤ m → X m / (m : ℝ) ^ 2 ≤ K * (X n / (n : ℝ) ^ 2))
    (h : ¬ Tendsto (fun n : ℕ => X n / (n : ℝ) ^ 2) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ 2 ≤ X n := by
  obtain ⟨ε, hε, hf⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ∃ m, n ≤ m ∧ ε ≤ X m / (m : ℝ) ^ 2 := by
    by_contra! hn
    refine h (Metric.tendsto_atTop.mpr fun ε hε => ?_)
    obtain ⟨n, hn⟩ := hn ε hε
    refine ⟨n, fun m hm => ?_⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg (div_nonneg (hX m) (sq_nonneg _))]
    exact hn m hm
  refine ⟨ε / K, div_pos hε hK, fun n hn => ?_⟩
  obtain ⟨m, hm, hl⟩ := hf n
  rw [← le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hn) 2), div_le_iff₀' hK]
  exact hl.trans (hs n m hn hm)

/-- A quadratic lower bound contradicts the records of a Wick field. -/
theorem not_quadratic [IsBoundaryPhase β] (hν : IsFreeBoundaryState β ν) {c : ℝ} (hc : 0 < c)
    (h : ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ 2 ≤ boxSum ν n) : False := by
  have hs := NonGaussian.Threshold.state_of_free hν
  have hg : ∀ x, 0 ≤ spinTwoPoint ν x := fun x => (hs.point x).1
  have hW := vanishingFourth_of_quadratic (ergodic_of_pure hs.stationary hs.pure) hs.pos
    (magnetization_free hν) hg hc h
  obtain ⟨_, _, _, hr⟩ := NonGaussian.Threshold.records_of_vanishing hν
    (Mesh.normalized_of_lattice (isLatticeField (varianceUnit ν hg))) hW
  obtain ⟨n, ⟨_, hn⟩, hl⟩ := (hr.and_eventually
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (-4 * Real.logb 2 c))).exists
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hb := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity) (h (2 ^ n) (by positivity))
  rw [Real.logb_mul hc.ne' (by positivity), Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_mul,
    Nat.cast_ofNat] at hb
  have hd : Budget.dyadicLog (boxSum ν) n = Real.logb 2 (boxSum ν (2 ^ n)) := rfl
  rw [hd] at hn
  linarith only [hb, hn, hl]

/-- The susceptibility is subquadratic whenever the planar magnetization
vanishes, at the onset of order as well as below it. -/
theorem susceptibility_subquadratic (hb : 0 < β) (hm : spontaneousMagnetization 2 β = 0)
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) :
    Tendsto (fun n : ℕ => susceptibility ν n / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have hν : IsFreeBoundaryState β ν := by
    rw [stationary_eq_isotropic_of_zero hb hm ht hg,
      ← XY.freeState_eq_isotropic hb.le (uniqueIsotropic_two hb)]
    exact XY.freeState_free hb.le
  have h₀ : ∀ x, 0 ≤ spinTwoPoint ν x :=
    (PhaseDiagram.Threshold.signed_input hb hm ht hg).2.2.twoPoint_nonneg
  by_cases hs : Summable (spinTwoPoint ν)
  · have hq : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
    refine squeeze_zero (fun n => div_nonneg (susceptibility_pos h₀ n).le (sq_nonneg _))
      (fun n => ?_) (hq.const_div_atTop (∑' x, spinTwoPoint ν x))
    exact div_le_div_of_nonneg_right (hs.sum_le_tsum _ fun x _ => h₀ x) (sq_nonneg _)
  · have := NonGaussian.Threshold.boundaryPhase_of_divergent hb hm hν hs
    by_contra hn
    obtain ⟨c, hc, h⟩ := quadratic_of_not_tendsto slidingConstant_pos
      (fun n => (susceptibility_pos h₀ n).le)
      (NonGaussian.Threshold.state_of_free hν).scale hn
    exact not_quadratic hν hc h

/-- On each coordinate axis the two-point function is `o(1/t)`. -/
theorem axial_decay (hb : 0 < β) (hm : spontaneousMagnetization 2 β = 0)
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) (i : Fin 3) :
    Tendsto (fun t : ℕ => (t : ℝ) * spinTwoPoint ν (Pi.single i (t : ℤ))) atTop (𝓝 0) := by
  obtain ⟨hr, hs, hp⟩ := PhaseDiagram.Threshold.signed_input hb hm ht hg
  have h := (susceptibility_subquadratic hb hm ht hg).const_mul pointDecayConstant
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun t =>
    mul_nonneg (Nat.cast_nonneg t) (hp.twoPoint_nonneg _)) ?_ h
  filter_upwards [eventually_gt_atTop 0] with t h₀
  have hd := spinTwoPoint_decay hr hs hp.twoPoint_nonneg h₀ (x := Pi.single i (t : ℤ))
    (by simpa using QFTInfra.LatticeMaximalCorrelation.coord_le_dist_zero (Pi.single i (t : ℤ)) i)
  have hn : (0 : ℝ) < t := Nat.cast_pos.mpr h₀
  refine (mul_le_mul_of_nonneg_left hd hn.le).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
