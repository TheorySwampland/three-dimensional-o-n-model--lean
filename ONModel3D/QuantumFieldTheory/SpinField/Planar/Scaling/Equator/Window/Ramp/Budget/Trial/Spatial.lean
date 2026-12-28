module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial.Exponential

/-!
# Every fixed positive moment of the spatial average

The constant depends on the scale bound, the cylinder twist and the
moment order. It is common to all inner radii, translated reference
boxes and admissible predictions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open scoped Topology

variable {r m n p : ℕ} {o x y : Site} {s : ℕ → ℝ} {β C : ℝ}
variable {F : Reading} {k : ℕ} {t L : ℝ}

theorem normalized_power (hs : Scale s β C) (hr : 1 ≤ r) (h : Control s C r F)
    (hn : 2*r ≤ n) (ht : 0 < t) (hb : Bound s r F n t)
    (p : ℕ) (hp : 1 ≤ p) (o : Site) :
    (∫ σ, (t * normalized s r F n o σ)^p ∂(reference n o).toMeasure) ≤
      (2*(p.factorial : ℝ)+1)^p := by
  let f := fun σ => t * normalized s r F n o σ
  have hc : Continuous f := continuous_const.mul (h.continuous_normalized hn o)
  have hf : 0 < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have he (σ) : f σ ^ p ≤ Real.exp (f σ) * p.factorial :=
    (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (f σ)
      (mul_nonneg ht.le (h.nonneg_normalized hs hr hn o σ)) p)
  refine (integral_mono (integrable (reference n o) (hc.pow p))
    ((integrable _ hc.rexp).mul_const (p.factorial : ℝ)) he).trans ?_
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right (hb o) hf.le).trans ?_
  have h₁ : 1 ≤ 2*(p.factorial : ℝ)+1 := le_add_of_nonneg_left (by positivity)
  exact (lt_add_one _).le.trans (le_self_pow₀ h₁ (by omega))

theorem moment (ht : Current.BoundedTwist) (hs : Scale s β C) (p : ℕ) (hp : 1 ≤ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ {r : ℕ} {F : Reading}, 1 ≤ r → Control s C r F →
      ∀ {n : ℕ}, 2*r ≤ n → ∀ o : Site,
        (∫ σ, (average F n o σ)^p ∂(reference n o).toMeasure) ≤ (K * s n / s r)^p := by
  obtain ⟨t,ht',hb⟩ := exponential ht hs
  let D := 2*(p.factorial : ℝ)+1
  refine ⟨D/t,by unfold D; positivity,?_⟩
  intro r F hr h n hn o
  have h₁ := hs.positive r hr
  have h₂ := hs.positive n (by omega)
  let a := t * (s r / s n)
  have ha : 0 < a := by unfold a; positivity
  have he : (∫ σ, (t * normalized s r F n o σ)^p ∂(reference n o).toMeasure) =
      a^p * ∫ σ, (average F n o σ)^p ∂(reference n o).toMeasure := by
    simp only [normalized_eq,← mul_assoc,mul_pow,integral_const_mul,a]
  have hz : a * (D/t * s n / s r) = D := by unfold a; field_simp
  apply le_of_mul_le_mul_left _ (pow_pos ha p)
  rw [← he,← mul_pow,hz]
  exact normalized_power hs hr h hn ht' (hb hr h hn) p hp o

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial
end
