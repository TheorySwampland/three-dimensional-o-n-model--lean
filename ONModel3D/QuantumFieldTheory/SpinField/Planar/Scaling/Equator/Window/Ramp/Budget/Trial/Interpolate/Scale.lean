module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate.Adjacent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep the actual radius in both smoothing estimates.
The terminal dyadic scale only has to be comparable to it. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate

open MeasureTheory Finset

variable {p : ℕ} {K C : ℝ}

theorem scale (hp : 0 < p) (hk : 1 ≤ K) (hc : 1 ≤ C) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
      [CompactSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {m : ℕ} {R A : ℝ} {Y : Ω → ℝ} {S Z : ℕ → Ω → ℝ},
      (2:ℝ)^m ≤ R → R ≤ K*2^m → 0 ≤ A →
      (∀ j ≤ m, Continuous (S j)) → (∀ j ≤ m, ∀ x, 0 ≤ S j x) →
      (∀ j < m, Continuous (Z j)) → (∀ j < m, ∀ x, 0 ≤ Z j x) →
      (∀ x, 0 ≤ Y x) → (∀ x, Y x ≤ S m x + ∑ j ∈ range m, Z j x) →
      (∀ j < m, ∀ x, Z j x ≤ S j x + S (j+1) x) →
      (∀ j < m, (∫ x, Z j x ∂μ) ≤ C*A*((2:ℝ)^j / R)^(4*p)) →
      (∀ j ≤ m, (∫ x, S j x^(2*p) ∂μ) ≤ (C*A*(R/2^j)^2)^(2*p)) →
      (∫ x, Y x^p ∂μ) ≤ (D*A)^p := by
  have hk₀ := zero_lt_one.trans_le hk
  have hc₀ := zero_lt_one.trans_le hc
  let B := 4*C*K^2
  have hB : C ≤ B := by
    rw [show B = C * (4*K^2) by unfold B; ring]
    exact le_mul_of_one_le_right hc₀.le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hk))
  obtain ⟨D,hD,h⟩ := dyadic hp (hc₀.le.trans hB)
  refine ⟨max 1 D,le_max_left ..,?_⟩
  intro Ω _ _ _ _ μ _ m R A Y S Z hr hr' ha hs hs' hz hz' hy hu he hl hh
  let F := fun j => if j < m then Z j else S m
  have hf (j) (_ : j ≤ m) : Continuous (F j) := by
    unfold F
    split
    · exact hz _ (by assumption)
    exact hs _ le_rfl
  have hf' (j) (_ : j ≤ m) (x) : 0 ≤ F j x := by
    unfold F
    split
    · exact hz' _ (by assumption) _
    exact hs' _ le_rfl _
  have ht (x) : Y x ≤ F m x + ∑ j ∈ range m, F j x := by
    have h₁ : F m = S m := ite_eq_right (lt_irrefl _)
    rw [h₁]
    exact (hu x).trans_eq (congrArg (S m x + ·) (sum_congr rfl fun j hj =>
      by rw [show F j = Z j from ite_eq_left (mem_range.mp hj)]))
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hr
  have hlow (j : ℕ) (hj : j < m) : (∫ x, F j x ∂μ) ≤ B*A*((2:ℝ)^j / 2^m)^(4*p) := by
    rw [show F j = Z j from ite_eq_left hj]
    exact (hl j hj).trans (mul_le_mul (mul_le_mul_of_nonneg_right hB ha)
      (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hr) _)
      (by positivity) (mul_nonneg (hc₀.le.trans hB) ha))
  refine (h μ ha hf hf' hy ht hlow ?_).trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (le_max_right ..) ha) p)
  intro j hj
  have h₁ : 0 ≤ C*A*(R/2^j)^2 := by positivity
  have h₂ : (∫ x, F j x^(2*p) ∂μ) ≤ (4*(C*A*(R/2^j)^2))^(2*p) := by
    rcases hj.eq_or_lt with h' | h'
    · rw [show F j = S m from ite_eq_right (not_lt.mpr h'.ge),h']
      exact (hh m le_rfl).trans (pow_le_pow_left₀ (by positivity)
        (le_mul_of_one_le_left (by positivity) (by norm_num)) _)
    rw [show F j = Z j from ite_eq_left h']
    refine adjacent (by positivity) h₁ (hs j hj) (hs _ h') (hs' j hj) (hs' _ h')
      (hz' j h') (he j h') (hh j hj) ((hh _ h').trans ?_)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hR.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))) _) (by positivity)) _
  refine h₂.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  calc
    _ ≤ 4 * (C*A*(K*2^m/2^j)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (by positivity) (div_le_div_of_nonneg_right hr' (by positivity)) _) (by positivity))
        (by norm_num)
    _ = B*A*((2:ℝ)^m / 2^j)^2 := by unfold B; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate
