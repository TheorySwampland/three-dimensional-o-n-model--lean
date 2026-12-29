module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Young
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Color.Half

/-! Absorb the small correlation term into the full moment, leaving only the previous order on the output side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open MeasureTheory

private theorem absorb {a b e C X Y H R : ℝ} (ha : 0 < a)
    (he : 2 * b * e ≤ min a 1) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hr : H^2 ≤ R) (h : Y ≤ b * (e * Real.sqrt Y * Real.sqrt X + C * H * Real.sqrt X)) :
    Y ≤ 2*a * X + ((b*C)^2 / a) * R := by
  have hxy : Real.sqrt Y * Real.sqrt X ≤ X + Y := by
    linarith only [sq_nonneg (Real.sqrt Y - Real.sqrt X),Real.sq_sqrt hx,Real.sq_sqrt hy,hx,hy]
  have hm : 2*b*e * (Real.sqrt Y * Real.sqrt X) ≤ a*X + Y := by
    have hi := mul_le_mul_of_nonneg_left hxy (le_min ha.le zero_le_one)
    linarith only [hi,mul_le_mul_of_nonneg_right he
      (show 0 ≤ Real.sqrt Y * Real.sqrt X by positivity),
      mul_le_mul_of_nonneg_right (min_le_left a 1) hx,
      mul_le_mul_of_nonneg_right (min_le_right a 1) hy]
  have hh : 2 * (b*C*H*Real.sqrt X) ≤ a*X + ((b*C)^2/a)*R := by
    rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ ha]
    have ht := sq_nonneg (a * Real.sqrt X - b*C*H)
    rw [sub_sq,mul_pow,Real.sq_sqrt hx] at ht
    linarith only [ht,mul_le_mul_of_nonneg_left hr (sq_nonneg (b*C))]
  linarith only [h,hm,hh]

theorem step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ} {τ : ℝ} {S : Set ((Ω → ℝ) × (Ω → ℝ))}
    (hp : 3 ≤ p) (hτ : 0 < τ)
    (hS : ∀ A ∈ S, MemLp A.1 (↑p) μ ∧ MemLp A.2 (↑p) μ ∧
      (∫ ω, |A.2 ω|^p ∂μ) = ∫ ω, A.1 ω * A.2 ω * |A.2 ω|^(p-2) ∂μ)
    (hm : ∀ ε > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ A ∈ S,
      (∫ ω, Real.sqrt (|A.1 ω|^p) * Real.sqrt (|A.2 ω|^p) ∂μ) ≤
        ε * Real.sqrt (lpNorm A.2 p μ ^ p) * Real.sqrt (lpNorm A.1 p μ ^ p) +
        C * (∫ ω, Real.sqrt (|A.2 ω|^p) ∂μ) * Real.sqrt (lpNorm A.1 p μ ^ p)) :
    ∃ D ≥ (0:ℝ), ∀ A ∈ S, lpNorm A.2 p μ ^ p ≤ τ^p * lpNorm A.1 p μ ^ p +
      D * lpNorm A.2 ↑(p-1:ℕ) μ ^ p := by
  let ε := min (τ^p / 2) 1 / (2 * 2^p)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨C,_,hc⟩ := hm ε he
  refine ⟨((2^p*C)^2 / (τ^p/2)),by positivity,fun A ha => ?_⟩
  obtain ⟨hx,hy,hh⟩ := hS A ha
  have h := (young hp hx hy hh).trans (mul_le_mul_of_nonneg_left (hc A ha)
    (by positivity))
  have hp' : 2 ≤ p := by omega
  have h₀ : MemLp (fun ω => |A.2 ω|) (↑(p-1:ℕ)) μ :=
    hy.norm.mono_exponent (Nat.cast_le.mpr (Nat.sub_le _ _))
  have hr := Color.half_moment hp' (fun ω => abs_nonneg (A.2 ω)) h₀
  rw [lpNorm_fun_abs hy.aestronglyMeasurable] at hr
  rw [Color.moment_eq (by omega : 0 < p) (fun ω => abs_nonneg (A.2 ω))
    hy.aestronglyMeasurable.norm,lpNorm_fun_abs hy.aestronglyMeasurable] at h
  have he' : 2 * 2^p * ε ≤ min (τ^p/2) 1 :=
    (mul_div_cancel₀ _ (by positivity : 2 * (2:ℝ)^p ≠ 0)).le
  simpa only [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using absorb (by positivity) he'
    (pow_nonneg lpNorm_nonneg _) (pow_nonneg lpNorm_nonneg _) hr h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
