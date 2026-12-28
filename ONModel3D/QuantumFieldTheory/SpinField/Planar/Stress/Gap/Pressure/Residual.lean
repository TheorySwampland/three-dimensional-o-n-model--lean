module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Comparison
import Mathlib.Tactic.Ring

/-!
# A common domination for the two signed readings

Both insertions and the constant subtracted from their product are
transferred to the same annular law. The absolute first moment there
controls any intervening packet, even with arbitrary signs.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Construction Critical NonGaussian MeasureTheory

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : ℕ} {C : ℝ}
    {X Y H : Observable}

def residual (X Y : Observable) (c : ℝ) : Observable := fun σ => X σ * Y σ - c

theorem bounded_residual (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (c : ℝ) :
    IsBoundedObservable (residual X Y c) :=
  (hX.mul hY).sub (Y := fun _ => c) (.of_continuous continuous_const)

theorem pairing_residual (ν : ProbabilityMeasure (SpinConfiguration 2)) (c : ℝ)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (hH : IsBoundedObservable H) :
    pairing ν (residual X Y c) H =
      pairing ν (X * Y) H - c * ∫ σ, H σ ∂ν.toMeasure := by
  simp only [pairing, residual, Pi.mul_apply, sub_mul]
  rw [integral_sub (((hX.mul hY).mul hH).integrable ν) ((hH.integrable ν).const_mul _),
    integral_const_mul]

def Dominated (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (X : Observable) (C : ℝ) : Prop :=
  ∀ H, IsBoundedObservable H → DependsOn H (Report.window 128 s : Set Site) →
    |pairing ν X H| ≤ C * ∫ σ, |H σ| ∂(localLaw s).toMeasure

theorem pairing_abs (ν : ProbabilityMeasure (SpinConfiguration 2)) (hX : IsBoundedObservable X)
    (hb : ∀ σ, |X σ| ≤ C) (hH : IsBoundedObservable H) :
    |pairing ν X H| ≤ C * ∫ σ, |H σ| ∂ν.toMeasure := by
  rw [pairing, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((hX.mul hH).integrable ν).abs ((hH.integrable ν).abs.const_mul _) ?_)
  intro σ
  change |X σ * H σ| ≤ C * |H σ|
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)

private theorem pair_le {F G : Observable} (hF : IsBoundedObservable F) (hG : IsBoundedObservable G)
    (hf : ∀ σ, |F σ| ≤ C) (hg : ∀ σ, |G σ| ≤ C) (hH : IsBoundedObservable H) :
    |pairing ν (F*G) H| ≤ C^2 * ∫ σ, |H σ| ∂ν.toMeasure := by
  apply pairing_abs ν (H := H) (X := F*G) (hF.mul hG) _ hH
  intro σ
  rw [Pi.mul_apply, abs_mul, sq]
  exact mul_le_mul (hf _) (hg _) (abs_nonneg _) ((abs_nonneg _).trans (hf σ))

namespace Frame

theorem single_bound (h : Frame ν s X Y C) : Dominated ν s X (C^2) := by
  intro H hH hh
  rw [h.single hH hh]
  exact pair_le h.inner.bounded h.restore.bounded h.inner.bound h.restore.bound hH

theorem residual_bound (h : Frame ν s X Y C) (hY : IsBoundedObservable Y) (c : ℝ) :
    Dominated ν s (residual X Y c) ((1+|c|)*C^2) := by
  intro H hH hh
  rw [pairing_residual ν c h.bounded hY hH, h.pair hH hh, h.total hH hh]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have h₁ := pair_le (ν := localLaw s) h.inner.bounded h.outer.bounded h.inner.bound h.outer.bound hH
  have h₂ := pair_le (ν := localLaw s) h.hole.bounded h.restore.bounded h.hole.bound h.restore.bound hH
  exact (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (abs_nonneg c))).trans_eq (by ring)

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
