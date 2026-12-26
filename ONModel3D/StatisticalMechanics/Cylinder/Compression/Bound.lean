module

public import ONModel3D.StatisticalMechanics.Cylinder.Compression.Trace

/-! Uniform trace bounds for both plane insertions. The Gaussian
integration can be performed inside the trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Compression

open Filter MeasureTheory
open Restriction (H)
open Smoothing (average)
open Rotor (orbital)
open scoped InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r n : ℕ} {ρ c B ε : ℝ}

theorem pair_bound (hR : IsType R) (n : ℕ) (g h : GroupO N) :
    ‖LinearMap.trace ℂ _ (R g * average (Smoothing.kernel N n) R * R h)‖ ≤
      Module.finrank ℂ (Smoothing.space N n) := by
  refine (ranked _ _ _ one_pos (contraction hR n) (fun x => (hR.2.2 h x).le)
    (fun x _ => by rw [hR.2.2, one_mul])).trans ?_
  rw [one_mul]
  exact Nat.cast_le.mpr (Smoothing.rank_bound n hR)

theorem bound (N : ℕ+) (n : ℕ) :
    ∃ M : ℕ, ∀ (d : ℕ+) (R : Action N d), IsType R → ∀ g : GroupO N,
      ‖LinearMap.trace ℂ _ (R g * average (Smoothing.kernel N n) R)‖ ≤ M := by
  refine ⟨Module.finrank ℂ (Smoothing.space N n), fun d R hR g => ?_⟩
  simpa only [map_one, mul_one] using pair_bound hR n g 1

theorem integral (hR : IsType R) (L : ℕ+) (r : ℕ) (ρ : ℝ) (n : ℕ) (h : H N) :
    (∫ a, LinearMap.trace ℂ _ (R (Rotor.turn L a) * average (Smoothing.kernel N n) R * R h.val)
      ∂Rotor.law N r ρ) =
      LinearMap.trace ℂ _ (orbital L r ρ R * average (Smoothing.kernel N n) R * R h.val) := by
  simpa only [mul_assoc] using Rotor.orbital_trace hR L r ρ
    (average (Smoothing.kernel N n) R * R h.val)

theorem integrable_trace (hR : IsType R) (L : ℕ+) (r : ℕ) (ρ : ℝ) (n : ℕ) (h : H N) :
    Integrable (fun a => LinearMap.trace ℂ _
      (R (Rotor.turn L a) * average (Smoothing.kernel N n) R * R h.val)) (Rotor.law N r ρ) := by
  let A := LinearMap.toContinuousLinearMap (average (Smoothing.kernel N n) R)
  exact (Rotor.read d).integrable_comp
    (((Rotor.integrable_act hR L r ρ).mul_const A).mul_const (Rotor.act R h.val))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Compression
end
