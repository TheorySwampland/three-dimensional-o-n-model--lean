module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Amplitude.Intensity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Amplitude.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine one affine derivative estimate with the two translated
optical estimates. Subtracting the same vacuum at both translates
is essential for preserving the gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Amplitude

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point radius)
open Strong (density logSize)
open Strong.Regular (value)
open Optics (intensity)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C d t T D V : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {p y : Point 2} {f L : Point 2 → ℝ}
variable (h : Cloud.Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2)

theorem optical_bound
    (hp : |Cloud.compactPair A φ f (L+1) 0 y - V| ≤ D)
    (hm : |Cloud.compactPair A φ f (L-1) 0 y - V| ≤ D) :
    |Tangent.optical A φ f L 1 y| ≤ D := by
  rw [Tangent.optical,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
  rw [abs_sub_comm] at hm
  exact (abs_sub_le _ _ _).trans ((add_le_add hp hm).trans_eq (by ring))

include h hρ in
theorem rate_bound (ht : t ∈ Icc (T/2) (2*T)) (hT : 0 < T) (hd : d ∈ Icc 2 3)
    (hy : y ≠ 0) (hf : f = t • density d 1 p) (hl : L = logarithm d t p)
    (hs : Optics.Whole f)
    (hp : |Cloud.compactPair A φ f (L+1) 0 y - V| ≤ D)
    (hm : |Cloud.compactPair A φ f (L-1) 0 y - V| ≤ D)
    (ha : |deriv (Expansion.curve A φ f f L y) 0| ≤ D) :
    |deriv (value A φ d p y) t| ≤ 7*D * (2/T) := by
  subst f L
  have ht' := (half_pos hT).trans_le ht.1
  have hd' : 0 < d := by linarith only [hd.1]
  have hv := optical_bound A hp hm
  have hu := variation_eq (φ := φ) A d (logarithm d t p) y
  dsimp only at hu
  rw [intensity_eq ht' hd'] at hu
  rw [intensity_deriv h A hρ ht' hd' hs hy,hu,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < t⁻¹/d)]
  have hD := (abs_nonneg _).trans ha
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonpos (by linarith only [hd'] : -2*d ≤ 0)]
    exact (add_le_add (mul_le_mul (by linarith only [hd.2] : -(-2*d) ≤ 6)
      ha (abs_nonneg _) (by norm_num)) hv).trans_eq (by ring)
  refine (div_le_self (by positivity : 0 ≤ t⁻¹) (by linarith only [hd.1] : 1 ≤ d)).trans ?_
  rw [← inv_div]
  exact inv_anti₀ (half_pos hT) ht.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Amplitude
end
