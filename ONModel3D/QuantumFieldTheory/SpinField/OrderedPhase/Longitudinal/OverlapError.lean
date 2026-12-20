module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.SparseError
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.OverlapDifference
import Mathlib.Tactic.Linarith

/-! Four overlaps after projection, longitudinal-zero/sparse.md, lines 62–72.
The two mixed products and the projected product have a common exponential
factor. The full product has an additional factor from the residual. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

private theorem absolute_error {X Z ε : ℝ} (hz : 0 < Z) (h : |X / Z - 1| ≤ ε) :
    |X - Z| ≤ ε * Z := by
  have he := mul_le_mul_of_nonneg_right h hz.le
  rwa [← abs_of_pos hz, ← abs_mul, abs_of_pos hz, sub_mul, div_mul_cancel₀ _ hz.ne',
    one_mul] at he

private theorem four_errors {A B C D E H ε : ℝ}
    (ha : |A - E * H| ≤ ε * (E * H)) (hb : |B - E| ≤ ε * E)
    (hc : |C - E| ≤ ε * E) (hd : |D - E| ≤ ε * E) :
    |A - B - C + D - E * (H - 1)| ≤ ε * E * (H + 3) := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [(abs_le.mp ha).1, (abs_le.mp hb).2, (abs_le.mp hc).2, (abs_le.mp hd).1]
  · linarith only [(abs_le.mp ha).2, (abs_le.mp hb).1, (abs_le.mp hc).1, (abs_le.mp hd).2]

variable {I : Type*} [Fintype I] [DecidableEq I] {a R t d : ℝ} {u v u' v' : I → ℝ}

theorem sum_density_difference_error (ha : a ∈ Set.Ioo 0 1) (hR : 0 < R)
    (hc : (Fintype.card I : ℝ) ≤ R^3) (hlarge : 2 * intensity t a ≤ R^2)
    (hu : ∀ i, |u i| ≤ R⁻¹) (hv : ∀ i, |v i| ≤ R⁻¹)
    (hu' : ∀ i, |u' i| ≤ R⁻¹) (hv' : ∀ i, |v' i| ≤ R⁻¹)
    (huv' : (∑ i, u i * v' i) = ∑ i, u' i * v' i)
    (hu'v : (∑ i, u' i * v i) = ∑ i, u' i * v' i)
    (hd : (∑ i, u i * v i) = (∑ i, u' i * v' i) + d) :
    |(∑ ω, recordWeight (t^2 / R^2) (fun _ => a) ω *
        (density a R u ω - density a R u' ω) * (density a R v ω - density a R v' ω)) -
      Real.exp (intensity t a * ∑ i, u' i * v' i) * (Real.exp (intensity t a * d) - 1)| ≤
      2 * (intensity t a)^2 / R * Real.exp (intensity t a * ∑ i, u' i * v' i) *
        (Real.exp (intensity t a * d) + 3) := by
  have h (p q : I → ℝ) (hp : ∀ i, |p i| ≤ R⁻¹) (hq : ∀ i, |q i| ≤ R⁻¹) :=
    absolute_error (Real.exp_pos _) (sum_density_mul_density_error ha hR hc hlarge hp hq)
  have h₁ := h u v hu hv
  have h₂ := h u v' hu hv'
  have h₃ := h u' v hu' hv
  rw [hd, mul_add, Real.exp_add] at h₁
  rw [huv'] at h₂
  rw [hu'v] at h₃
  rw [sum_overlap_difference]
  exact four_errors h₁ h₂ h₃ (h u' v' hu' hv')

theorem abs_sum_density_difference_le (ha : a ∈ Set.Ioo 0 1) (hR : 0 < R)
    (hc : (Fintype.card I : ℝ) ≤ R^3) (hlarge : 2 * intensity t a ≤ R^2)
    (hu : ∀ i, |u i| ≤ R⁻¹) (hv : ∀ i, |v i| ≤ R⁻¹)
    (hu' : ∀ i, |u' i| ≤ R⁻¹) (hv' : ∀ i, |v' i| ≤ R⁻¹)
    (huv' : (∑ i, u i * v' i) = ∑ i, u' i * v' i)
    (hu'v : (∑ i, u' i * v i) = ∑ i, u' i * v' i)
    (hd : (∑ i, u i * v i) = (∑ i, u' i * v' i) + d) :
    |∑ ω, recordWeight (t^2 / R^2) (fun _ => a) ω *
      (density a R u ω - density a R u' ω) * (density a R v ω - density a R v' ω)| ≤
      Real.exp (intensity t a * ∑ i, u' i * v' i) * |Real.exp (intensity t a * d) - 1| +
      2 * (intensity t a)^2 / R * Real.exp (intensity t a * ∑ i, u' i * v' i) *
        (Real.exp (intensity t a * d) + 3) := by
  have he := sum_density_difference_error ha hR hc hlarge hu hv hu' hv' huv' hu'v hd
  have hb := (le_abs_self _).trans ((abs_abs_sub_abs_le_abs_sub _ _).trans he)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hb
  exact sub_le_iff_le_add'.mp hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
