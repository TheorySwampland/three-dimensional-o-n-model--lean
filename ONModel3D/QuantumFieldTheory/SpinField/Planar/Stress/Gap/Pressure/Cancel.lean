module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Positive

/-!
# From the pressure estimate to a bound on the residual constant

The restoring density is nonnegative. Together with the bounded
inner density it controls the reciprocal normalization of the two
covariance comparisons, uniformly in the longitudinal profile.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Critical NonGaussian MeasureTheory

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : ℕ}
    {C ε : ℝ} {X Y : Observable} {w : Site → ℝ}

private theorem abs_read (s : ℕ) (w : Site → ℝ) (hX : IsBoundedObservable X)
    (hb : ∀ σ, |X σ| ≤ C) : |read (4*s) w X| ≤ C := by
  rw [read, tilted, volume_eq, abs_div, abs_of_pos (potential_integral_pos _ _ _),
    div_le_iff₀ (potential_integral_pos _ _ _)]
  have hp (σ) : 0 < potential (4*s) w σ := Real.exp_pos _
  simpa only [pairing, abs_of_pos (hp _), localLaw] using
    pairing_abs (localLaw s) hX hb (potential_bounded (4*s) w)

namespace Frame

theorem restore_le (h : Frame ν s X Y C) (hν : IsFreeBoundaryState betaChi ν)
    (hw : ∀ x, 0 ≤ w x) : 1 ≤ C * read (4*s) w h.ρ := by
  rw [read, tilted, ← mul_div_assoc, one_le_div (potential_integral_pos _ _ _)]
  refine (pressure_le hν (4*s) hw).trans ?_
  have hb := potential_bounded (4*s) w
  have hs := (potential_support (4*s) w).mono (Finset.coe_subset.mpr (middle_window s))
  rw [h.total hb hs, volume_eq, ← integral_const_mul, pairing]
  refine integral_mono (((h.hole.bounded.mul h.restore.bounded).mul hb).integrable (localLaw s))
    (((h.restore.bounded.mul hb).integrable (localLaw s)).const_mul C) ?_
  intro σ
  change h.d σ * h.ρ σ * potential (4*s) w σ ≤ C * (h.ρ σ * potential (4*s) w σ)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (h.hole.bound σ))
    (mul_nonneg (h.nonneg _) (Real.exp_pos _).le)

theorem constant_le (h : Frame ν s X Y C) (hν : IsFreeBoundaryState betaChi ν)
    (hC : 0 < C) (he : 0 ≤ ε) (hY : IsBoundedObservable Y)
    (hw : ∀ x, 0 ≤ w x) (hm : Mixes (4*s) w ε) (c : ℝ) :
    |c| ≤ |pairing ν (residual X Y c) (potential (4*s) w)| +
      C^2 * |pairing ν X (potential (4*s) w)| + (1+C^2)*(C*C*ε) := by
  let T := potential (4*s) w
  have ht := potential_bounded (4*s) w
  have hs := (potential_support (4*s) w).mono (Finset.coe_subset.mpr (middle_window s))
  have hi := h.inner.support.mono (Finset.coe_subset.mpr (shell_inner s))
  have ho := h.outer.support
  have hr := h.restore.support
  rw [shell_outer] at ho hr
  have hu := hm h.f h.ρ C C h.inner.bounded.1 hi h.even h.inner.bound
    h.restore.bounded.1 hr h.restore.bound
  have hv := hm h.f h.g C C h.inner.bounded.1 hi h.even h.inner.bound
    h.outer.bounded.1 ho h.outer.bound
  have h₁ : read (4*s) w (h.f*h.ρ) =
      pairing ν X T / (∫ σ, T σ ∂(Report.freeLaw (volume (4*s))).toMeasure) := by
    rw [h.single ht hs, read, tilted, volume_eq]
    rfl
  have h₂ : read (4*s) w (h.f*h.g) =
      pairing ν (X*Y) T / (∫ σ, T σ ∂(Report.freeLaw (volume (4*s))).toMeasure) := by
    rw [h.pair ht hs, read, tilted, volume_eq]
    rfl
  rw [h₁] at hu
  rw [h₂] at hv
  rw [pairing_residual ν c h.bounded hY ht]
  exact cancel hC he (potential_integral_pos _ _ _) (pressure_ge_one hν (4*s) hw)
    (pressure_le hν (4*s) hw) (abs_read s w h.outer.bounded h.outer.bound)
    (h.restore_le hν hw) hu hv

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
