module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Scale
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.RareSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The expected conditional covariance of two signs decays like a stretched
exponential of their distance. The constants depend only on the coupling, the
mean, the sub-Gaussian constant and the rate of small amplitudes,
continuity/scalar-variance/projection.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical Topology
open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement (tendsto_box)

variable {A : Type*} [MeasurableSpace A] {P : Measure A} [IsProbabilityMeasure P]
  {a : A → Site → ℝ} {β η h K : ℝ}

theorem exists_dist (x y : Site) : ∃ L : ℕ, dist x y = (L:ℝ) := by
  obtain ⟨L, hL⟩ := Scalar.exists_distance (x - y)
  exact ⟨L, by rw [← hL, dist_zero_right, dist_eq_norm]⟩

/-- The two error terms of one scale as a stretched exponential. -/
theorem stretched_le {q : ℝ} (hq : q ∈ Set.Ioc (0:ℝ) 1) {r k L : ℕ} (hr : 1 ≤ r)
    (hk : L < 32*r*k^4) :
    (1 - q)^(k/4) + 6 * Real.exp (-(k:ℝ)) ≤
      9 * Real.exp (-(q / (4 * (32*r : ℝ)^(1/4 : ℝ)) * (L:ℝ)^(1/4 : ℝ))) := by
  have hr0 : (0:ℝ) < 32*r := by have : (1:ℝ) ≤ r := by exact_mod_cast hr
                                positivity
  have hp := Real.rpow_pos_of_pos hr0 (1/4 : ℝ)
  have hroot : (L:ℝ)^(1/4 : ℝ) ≤ (32*r : ℝ)^(1/4 : ℝ) * k := by
    have h : (L:ℝ) ≤ 32*r*(k:ℝ)^4 := by exact_mod_cast hk.le
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) h (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow hr0.le (by positivity), ← Real.rpow_natCast (k:ℝ) 4,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have he : q / (4 * (32*r : ℝ)^(1/4 : ℝ)) * (L:ℝ)^(1/4 : ℝ) ≤ q * k / 4 := by
    refine (mul_le_mul_of_nonneg_left hroot (by have := hq.1; positivity)).trans_eq ?_
    field_simp
  have h1 : (1 - q)^(k/4) ≤ 3 * Real.exp (-(q * k / 4)) := by
    have h2 : 1 - q ≤ Real.exp (-q) := by linarith only [Real.add_one_le_exp (-q)]
    refine (pow_le_pow_left₀ (sub_nonneg.mpr hq.2) h2 _).trans ?_
    rw [← Real.exp_natCast_mul]
    have h3 : (k:ℝ)/4 - 1 ≤ ((k/4 : ℕ):ℝ) := by
      have : (k:ℝ) ≤ 4 * ((k/4 : ℕ):ℝ) + 4 := by exact_mod_cast (by omega : k ≤ 4*(k/4) + 4)
      linarith only [this]
    calc
      _ ≤ Real.exp (1 + -(q * k / 4)) := Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_left h3 hq.1.le
        linarith only [this, hq.2])
      _ ≤ _ := by
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num))
          (Real.exp_pos _).le
  have h4 : Real.exp (-(k:ℝ)) ≤ Real.exp (-(q * k / 4)) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have : q * k ≤ k := mul_le_of_le_one_left (Nat.cast_nonneg _) hq.2
    linarith only [this, mul_nonneg hq.1.le (Nat.cast_nonneg (α := ℝ) k),
      Nat.cast_nonneg (α := ℝ) k]
  have h5 := Real.exp_le_exp.mpr (neg_le_neg he)
  linarith only [h1, h4, h5]

/-- The expected conditional covariance is a stretched exponential in the
distance, uniformly in all random amplitudes with the same constants. -/
theorem exists_decay {m : ℝ} (hβ : 0 < β) (hm : 0 < m) (hK : 0 < K) {δ : ℝ → ℝ}
    (hδ : ∀ ε, 0 < ε → 0 < δ ε) : ∃ c : ℝ, 0 < c ∧
      ∀ {A : Type*} [MeasurableSpace A] (P : Measure A) [IsProbabilityMeasure P]
        (a : A → Site → ℝ) (η h : ℝ), 0 ≤ η → h ∈ Set.Icc m 1 → IsSignal P a β η h K →
        (∀ ε, 0 < ε → IsSparse P a (δ ε) ε) → ∀ x y : Site,
          (∫ ω, signCovariance β η (a ω) x y ∂P) ≤
            9 * Real.exp (-(c * dist x y ^ (1/4 : ℝ))) := by
  have hc : 0 < m^4 / (1024*K) := by positivity
  obtain ⟨r, hr, hrc⟩ := Scalar.bad_scale hc
  let d := δ (sparseRate r)
  have hd : 0 < d := hδ _ (sparseRate_pos r)
  let q := success (β * (d*d)) r
  have hq : q ∈ Set.Ioc (0:ℝ) 1 := ⟨success_pos (by positivity) r, success_le _ _⟩
  have hr0 : (0:ℝ) < 32*r := by have : (0:ℝ) < r := Nat.cast_pos.mpr hr
                                positivity
  have hp := Real.rpow_pos_of_pos hr0 (1/4 : ℝ)
  refine ⟨q / (4 * (32*r : ℝ)^(1/4 : ℝ)), by have := hq.1; positivity, ?_⟩
  intro A _ P _ a η h hη hh hs hsp x y
  have hrc' : Scalar.badRate * Scalar.spreadEnergy ≤ h^4 / (1024*K) * (r:ℝ) :=
    (hrc r le_rfl).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hm.le hh.1 4) (by positivity)) (Nat.cast_nonneg r))
  obtain ⟨L, hL⟩ := exists_dist x y
  rw [hL]
  by_cases h2 : 2*r ≤ L
  · obtain ⟨k, hk, hle⟩ := hs.scale_le hβ.le hη ⟨hm.trans_le hh.1, hh.2⟩ hK hr hrc' hd.le
      (hsp _ (sparseRate_pos r)) hL h2
    exact hle.trans (stretched_le hq hr hk)
  · have hint : (∫ ω, signCovariance β η (a ω) x y ∂P) ≤ 2 := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun ω => signCovariance_nonneg hβ.le
        (fun z => (hs.range ω z).1) x y) (integrable_const 2) (ae_of_all _ fun ω =>
          signCovariance_le hβ.le (fun z => (hs.range ω z).1) x y)).trans_eq ?_
      rw [integral_const, probReal_univ, one_smul]
    refine hint.trans ?_
    have hLr : (L:ℝ) ≤ 32*r := by exact_mod_cast (by omega : L ≤ 32*r)
    have hle : q / (4 * (32*r : ℝ)^(1/4 : ℝ)) * (L:ℝ)^(1/4 : ℝ) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hLr
        (by norm_num)) (by have := hq.1; positivity)).trans ?_
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      have := mul_le_mul_of_nonneg_right hq.2 hp.le
      linarith only [this, hp]
    have := Real.exp_le_exp.mpr (neg_le_neg hle)
    have h3 : (1/3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) (Real.exp_one_lt_d9.le.trans (by norm_num))
    linarith only [this, h3]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
