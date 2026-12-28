module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Eighth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Interpolation

/-! Combine the unconditional walk comparison and the two
local predictions. The cutoff is chosen after the polynomial
costs of the individual reports. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
open StatisticalMechanics.FixedCenter.Five
variable {K : Type} [Fintype K]
namespace Channel

variable (A : Channel I K) (g : NonGaussian.Bridge.Graph I E) (S : Finset I)
    (ξ : I → Spin 2)
    (y : K → ℝ)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

/-- The denominator may be the two-point function of the full
free state, which dominates the finite mass. -/
def fraction (a b : I) (M : ℝ) := (misses g S a b).toReal / M

theorem fraction_bounds (a b : I) {M : ℝ} (hm : response g 1 a b ≤ M) :
    fraction g S a b M ∈ Set.Icc (0:ℝ) 1 := by
  have hf := (response_nonneg g 1 a b).trans hm
  refine ⟨div_nonneg ENNReal.toReal_nonneg hf, ?_⟩
  rcases hf.eq_or_lt with h|h
  · simp [fraction,← h]
  exact (div_le_one h).mpr (le_trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)
    ((through_add_real g S a b).trans_le hm))

theorem fraction_mass (a b : I) {M : ℝ} (hm : response g 1 a b ≤ M) :
    M * fraction g S a b M = (misses g S a b).toReal := by
  rcases ((response_nonneg g 1 a b).trans hm).eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact le_antisymm ENNReal.toReal_nonneg (le_trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)
      ((through_add_real g S a b).trans_le (hm.trans_eq h.symm)))
  exact mul_div_cancel₀ _ h.ne'

theorem second_bound (i j : Fin 2) (a b : I)
    {P C W H : ℝ} (hp : 0 < P) (hc : 0 ≤ C) (hw : 1 ≤ W) (hh : 1 ≤ H)
    {M : ℝ} (hm : response g 1 a b ≤ M) (hr : M ≤ C * P)
    (h₈ : A.moment g S i j a b 8 ≤ C * P^8 * W^84) :
    A.moment g S i j a b 2 ≤
      C * P^2 * (H^25 * fraction g S a b M + 2 * W^13 / H) := by
  have hf : Bounded (fun z : (I → Spin 2) × (K → ℝ) => A.cov g S z.1 z.2 i j a b) :=
    ⟨(A.cov_cont g S i j a b).measurable, 2, fun _ => A.cov_bound g S _ _ i j a b⟩
  have hl := fraction_bounds g S a b hm
  have h₁ : A.moment g S i j a b 1 ≤ C * P * fraction g S a b M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hr hl.1)
    rw [fraction_mass g S a b hm]
    linarith only [A.first g S i j a b,
      show 0 ≤ (misses g S a b).toReal from ENNReal.toReal_nonneg]
  rw [A.moment_joint] at h₁ h₈ ⊢
  simp only [pow_one] at h₁
  exact covariance_cost _ hf hc hp hh hw hl.1 hl.2 h₁ h₈


/-- The sixteenth moments concern only single-site predictions on
a larger exact record that separates the two sites. -/
theorem observed_bound {D U : Finset I} (hs : S ⊆ D) (hd : Split g D U)
    {a b : I} (ha : a ∈ U) (hb : b ∉ U) {i j : Fin 2} {P C X Y H : ℝ}
    (hp : 0 < P) (hc : 1 ≤ C) (hx : 1 ≤ X) (hy : 1 ≤ Y) (hh : 1 ≤ H)
    {M : ℝ} (hm : response g 1 a b ≤ M) (hr : M ≤ 256 * C^2 * P)
    (hl : A.estimate g D (coord i a) 16 ≤ C^2 * P^8 * X^168)
    (hk : A.estimate g D (coord j b) 16 ≤ C^2 * P^8 * Y^168) :
    A.moment g S i j a b 2 ≤
      (256 * C^2) * P^2 * (H^25 * fraction g S a b M + 2 * (X*Y)^13 / H) := by
  refine A.second_bound g S i j a b hp (by positivity) (one_le_mul_of_one_le_of_one_le hx hy)
    hh hm hr ?_
  have hx' : A.estimate g D (coord i a) 16 ≤ (C * P^4 * X^84)^2 :=
    hl.trans_eq (by ring)
  have hy' : A.estimate g D (coord j b) 16 ≤ (C * P^4 * Y^84)^2 :=
    hk.trans_eq (by ring)
  have hC := zero_lt_one.trans_le hc
  exact (A.two_roots g S hs hd ha hb (by positivity) (by positivity) hx' hy').trans_eq (by ring)

end Channel

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
