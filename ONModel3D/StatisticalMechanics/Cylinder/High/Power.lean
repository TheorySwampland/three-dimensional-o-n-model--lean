module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Norm
import Mathlib.Tactic

/-! Rayleigh lower and Hilbert–Schmidt upper bounds for a positive number of repeated periods. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N L b d : ℕ+} {β ρ m δ h ε : ℝ}

open FixedCenter.Large.Cylinder

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {K : C(Y × Y, ℝ)} {r : ℕ}

omit [CompactSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y] in
theorem nonneg_square (μ : Measure Y) (K : C(Y × Y, ℝ)) : 0 ≤ square μ K :=
  integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

theorem power_power (μ : Measure Y) [IsProbabilityMeasure μ] (K : C(Y × Y, ℝ)) (j r : ℕ) :
    power μ (power μ K j) r = power μ K ((r+1)*(j+1)-1) := by
  induction r with
  | zero => simp only [power, zero_add, one_mul, Nat.add_sub_cancel]
  | succ r ih =>
    rw [power_succ, ih, comp_power]
    congr 1
    have hp : 0 < (r+1)*(j+1) := by positivity
    rw [Nat.succ_mul (r+1)]
    omega

theorem square_comp (μ : Measure Y) [IsProbabilityMeasure μ] (K L : C(Y × Y, ℝ)) :
    square μ (comp μ K L) ≤ square μ K * square μ L := by
  let col (M : C(Y × Y, ℝ)) (y : Y) : C(Y, ℝ) :=
    M.comp ⟨fun x => (x,y), continuous_id.prodMk continuous_const⟩
  have hs (M : C(Y × Y, ℝ)) :
      square μ M = ∫ y, mass μ (col M y) ∂μ := by
    unfold square
    exact integral_integral_swap (M.continuous.norm.pow 2 |>.integrable_of_hasCompactSupport
      (.of_compactSpace _))
  rw [hs (comp μ K L), hs L, ← integral_const_mul]
  have hc (M : C(Y × Y, ℝ)) : Continuous fun y => mass μ (col M y) := by
    change Continuous (fun y => ∫ x, ‖M (x,y)‖^2 ∂μ)
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := μ) (f := fun y x => ‖M (x,y)‖^2)
        ((continuous_pow 2).comp (M.continuous.comp continuous_swap).norm) isCompact_univ
  refine integral_mono (integrable_of_continuous μ (hc _))
    (integrable_of_continuous μ (continuous_const.mul (hc _))) fun y => ?_
  exact mass_act_le K (col L y)

theorem square_power (μ : Measure Y) [IsProbabilityMeasure μ] (K : C(Y × Y, ℝ)) (r : ℕ) :
    square μ (power μ K r) ≤ square μ K ^ (r+1) := by
  induction r with
  | zero => rw [pow_one]; exact le_rfl
  | succ r ih =>
    rw [power_succ, pow_succ' _ (r+1)]
    exact (square_comp _ _ _).trans (mul_le_mul_of_nonneg_left ih (nonneg_square _ _))

def value (μ : Measure Y) [IsProbabilityMeasure μ] (K : C(Y × Y, ℝ)) (f g : C(Y, ℝ)) :=
  ∫ x, f x * act μ K g x ∂μ

theorem value_power (hK : Hermitian K) (f g : C(Y, ℝ)) (r : ℕ) :
    (value μ K f g ^ 2) ^ (r+1) ≤
      (mass μ f * mass μ g) ^ (r+1) * square μ (power μ K r) := by
  have hp : value μ K f g ^ 2 ≤ mass μ f * mass μ (act μ K g) := by
    simpa only [value, Real.norm_eq_abs, sq_abs, RCLike.conj_to_real] using
      norm_pair_sq_le (ρ := μ) f (act μ K g)
  have ht := hK.mass_iterate_le (ρ := μ) g (k := 1) (J := r) (by omega)
  simp only [Function.iterate_one, pow_one] at ht
  refine (pow_le_pow_left₀ (sq_nonneg _) hp (r+1)).trans ?_
  rw [mul_pow, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (pow_nonneg (mass_nonneg _) _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
