module

public import ONModel3D.StatisticalMechanics.Cylinder.Model.Smoothed
import Mathlib.Tactic.Linarith

/-! The same smoothing level is used at the moving group argument
and at the identity. The scalar Casimir factor is a contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Model

open Filter MeasureTheory
open Restriction (H)
open Character (haar)
open scoped ComplexConjugate InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r n : ℕ} {ρ c B ε : ℝ}

theorem compare {A : Module.End ℂ (Carrier d)} (hR : IsType R)
    (hρ : 0 < ρ) (hr : 0 < r) (hc : HasCasimir R c) (y : Square L)
    (hA : ∀ g : GroupO N, ‖K R g 1 (Fock.partition r (Fock.translation y)) -
      K R g A (Fock.partition r (Fock.translation y))‖ ≤ ε)
    (hm : ‖(∫ a, K R (Rotor.turn L a) A (Fock.partition r (Fock.translation y))
      ∂Rotor.law N r ρ) - (Real.exp (-(r:ℝ) * shift ρ c L) : ℂ) *
        K R 1 A (Fock.partition r (Fock.translation y))‖ ≤ ε) :
    ‖(∫ a, G R r y a ∂Rotor.law N r ρ) -
      (Real.exp (-(r:ℝ) * shift ρ c L) : ℂ) * Energy.translated R r y‖ ≤ 3 * ε := by
  let f := Fock.partition (N := N) r (Fock.translation y)
  let z : ℂ := Real.exp (-(r:ℝ) * shift ρ c L)
  have hf := Fock.continuous_translation N hr y
  have hu : ‖z * K R 1 A f - z * Energy.translated R r y‖ ≤ ε := by
    rw [← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (scalar_le hR hc hρ L r)).trans ?_
    rw [← identity hR hr, norm_sub_rev]
    exact hA _
  have h₁ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (Model.change hR L r ρ hf hA) hm)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ hu).trans_eq (by ring))

theorem of_smoothing (N : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) (hB : 0 < B) (hε : 0 < ε)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ (d : ℕ+) (R : Action N d), IsType R →
      ∀ (g : GroupO N) (L : ℕ+) (y : Square L),
        ‖K R g 1 (Fock.partition r (Fock.translation y)) -
          K R g (Smoothing.average (Smoothing.kernel N n) R)
            (Fock.partition r (Fock.translation y))‖ < ε/4) :
    ∀ᶠ L : ℕ+ in atTop, ∀ (d : ℕ+) (R : Action N d), IsType R →
      DegreeLE R (B * Real.sqrt L.val) → ∀ c : ℝ, HasCasimir R c → ∀ y : Square L,
        ‖(∫ a, G R r y a ∂Rotor.law N r ρ) -
          (Real.exp (-(r:ℝ) * shift ρ c L) : ℂ) * Energy.translated R r y‖ < ε := by
  obtain ⟨n, hn⟩ := hs.exists
  filter_upwards [smoothed N n hρ hr hB (show 0 < ε/4 by positivity)]
    with L hL d R hR hd c hc y
  exact (compare hR hρ hr hc y (fun g => (hn d R hR g L y).le)
    (hL d R hR hd c hc y)).trans_lt (by linarith only [hε])

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Model
end
