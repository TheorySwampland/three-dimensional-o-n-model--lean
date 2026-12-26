module

public import ONModel3D.StatisticalMechanics.Cylinder.Model.Swap

/-! For a fixed smoothing kernel the trace estimate can be integrated
against the translated oscillator partition, uniformly in the translation. -/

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

theorem smoothed (N : ℕ+) (n : ℕ) (hρ : 0 < ρ) (hr : 0 < r) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ L : ℕ+ in atTop, ∀ (d : ℕ+) (R : Action N d), IsType R →
      DegreeLE R (B * Real.sqrt L.val) → ∀ c : ℝ, HasCasimir R c → ∀ y : Square L,
        let A := average (Smoothing.kernel N n) R
        let f := Fock.partition (N := N) r (Fock.translation y)
        ‖(∫ a, K R (Rotor.turn L a) A f ∂Rotor.law N r ρ) -
          (Real.exp (-(r:ℝ) * shift ρ c L) : ℂ) * K R 1 A f‖ ≤ ε := by
  let M := Real.exp (Shape.d N * Shape.B r)
  have hm : 0 < M := Real.exp_pos _
  filter_upwards [Compression.limit N n hρ hr hB (div_pos hε hm)]
    with L hL d R hR hD c hc y
  have hf := Fock.continuous_translation N hr y
  dsimp only
  rw [averaged_K hR _ _ _ _ hf, identity_K hR]
  exact (front_bound hR _ _ hf (Fock.translation_bound hr y)
    (fun h => hL d R hR hD c hc h.val)).trans_eq (div_mul_cancel₀ _ hm.ne')

theorem scalar_le (hR : IsType R) (hc : HasCasimir R c) (hρ : 0 < ρ) (L : ℕ+) (r : ℕ) :
    ‖(Real.exp (-(r:ℝ) * shift ρ c L) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have hp := Casimir.nonneg hR hc
  unfold shift
  exact mul_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)

theorem change (hR : IsType R) (L : ℕ+) (r : ℕ) (ρ : ℝ)
    {f : H N → ℂ} (hf : Continuous f) {A : Module.End ℂ (Carrier d)}
    (hA : ∀ g : GroupO N, ‖K R g 1 f - K R g A f‖ ≤ ε) :
    ‖(∫ a, K R (Rotor.turn L a) 1 f ∂Rotor.law N r ρ) -
      (∫ a, K R (Rotor.turn L a) A f ∂Rotor.law N r ρ)‖ ≤ ε := by
  rw [← integral_sub (integrable_K hR L r ρ 1 hf) (integrable_K hR L r ρ A hf)]
  exact (norm_integral_le_of_norm_le_const
    (ae_of_all _ fun a => hA (Rotor.turn L a))).trans_eq (by simp)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Model
end
