module

public import ONModel3D.StatisticalMechanics.Cylinder.Model.Gaussian

/-! Interchange Gaussian and stabilizer integrations, keeping the
smoothed factor between the Gaussian average and the stabilizer action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Model

open Filter MeasureTheory
open Restriction (H)
open Character (haar)
open scoped ComplexConjugate InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r n : ℕ} {ρ c B ε : ℝ}

open Smoothing (average)
open Rotor (orbital)

theorem averaged_K (hR : IsType R) (L : ℕ+) (r : ℕ) (ρ : ℝ) (n : ℕ)
    {f : H N → ℂ} (hf : Continuous f) :
    (∫ a, K R (Rotor.turn L a) (average (Smoothing.kernel N n) R) f ∂Rotor.law N r ρ) =
      ∫ h : H N, conj (LinearMap.trace ℂ _
        (orbital L r ρ R * average (Smoothing.kernel N n) R * R h.val)) * f h ∂haar (H N) := by
  let A := average (Smoothing.kernel N n) R
  unfold K
  rw [integral_integral_swap (integrable_test hR L r ρ A hf)]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  dsimp only
  rw [integral_mul_const, integral_conj, Compression.rotated_integral hR]

theorem identity_K (hR : IsType R) (n : ℕ) (f : H N → ℂ) :
    K R 1 (average (Smoothing.kernel N n) R) f =
      ∫ h : H N, conj (LinearMap.trace ℂ _
        (average (Smoothing.kernel N n) R * R h.val)) * f h ∂haar (H N) := by
  unfold K
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  dsimp only
  rw [one_mul, Compression.commute hR]

theorem front (hR : IsType R) (T : Module.End ℂ (Carrier d)) :
    Continuous (fun h : H N => LinearMap.trace ℂ _ (T * R h.val)) :=
  Character.continuous_trace (A := fun h : H N => T * R h.val)
    fun x => T.continuous_of_finiteDimensional.comp ((hR.2.1 x).comp continuous_subtypeVal)

theorem integrable_front (hR : IsType R) (T : Module.End ℂ (Carrier d))
    {f : H N → ℂ} (hf : Continuous f) :
    Integrable (fun h : H N => conj (LinearMap.trace ℂ _ (T * R h.val)) * f h)
      (haar (H N)) :=
  ((Complex.continuous_conj.comp (front hR T)).mul hf).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem front_bound (hR : IsType R) (T A : Module.End ℂ (Carrier d))
    {f : H N → ℂ} (hf : Continuous f) {b z : ℝ} (hF : ∀ h, ‖f h‖ ≤ b)
    (he : ∀ h : H N, ‖LinearMap.trace ℂ _ (T * R h.val) -
      (z:ℂ) * LinearMap.trace ℂ _ (A * R h.val)‖ ≤ ε) :
    ‖(∫ h : H N, conj (LinearMap.trace ℂ _ (T * R h.val)) * f h ∂haar (H N)) -
      (z:ℂ) * (∫ h : H N, conj (LinearMap.trace ℂ _ (A * R h.val)) * f h ∂haar (H N))‖ ≤
        ε * b := by
  rw [← integral_const_mul, ← integral_sub (integrable_front hR T hf)
    ((integrable_front hR A hf).const_mul _)]
  refine (norm_integral_le_of_norm_le_const (C := ε*b) (ae_of_all _ fun h => ?_)).trans ?_
  · rw [← mul_assoc, ← sub_mul, norm_mul]
    have hx := he h
    rw [← Complex.norm_conj, map_sub, map_mul (starRingEnd ℂ), Complex.conj_ofReal] at hx
    exact mul_le_mul hx (hF h) (norm_nonneg _) ((norm_nonneg _).trans hx)
  simp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Model
end
