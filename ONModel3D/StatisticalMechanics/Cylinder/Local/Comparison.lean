module

public import ONModel3D.StatisticalMechanics.Cylinder.Local.Smoothing
public import ONModel3D.StatisticalMechanics.Cylinder.Model.Tolerance

/-! Choose a single smoothing level before the width cutoff. The
bounded trace of this smoothing operator then fixes the precision
needed for the local affinity estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Local

open Filter MeasureTheory
open Restriction (H)
open Character (haar)
open Model (K)
open scoped InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r n : ℕ} {β ρ ε δ : ℝ}

theorem of_smoothing (hβ : 0 ≤ β) (hρ : 0 < ρ) (hr : 0 < r)
    (hi : Input N β ρ r) {M : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ (d : ℕ+) (R : Action N d), IsType R →
      ∀ (g : GroupO N) (L : ℕ+) (y : Square L),
        ‖K R g 1 (Fock.partition r (Fock.translation y)) -
          K R g (Smoothing.average (Smoothing.kernel N n) R)
            (Fock.partition r (Fock.translation y))‖ < ε/4) :
    ∀ᶠ L in Shape.widths, ∀ a : Rotor.Field N, ‖a‖ ≤ M →
      ∀ (d : ℕ+) (R : Action N d), IsType R → ∀ y : Square L,
        ‖K R (Rotor.turn L a) 1 (test β r (Rotor.turn L a) y) -
          factor ρ r a * Model.G R r y a‖ < ε := by
  obtain ⟨n, hn, ht⟩ := (hs.and (hi.smoothing hβ hr (show 0 < ε/4 by positivity))).exists
  obtain ⟨η, hη, hc⟩ := Model.tolerance N n hε
  filter_upwards [ht, hi M hM η hη] with L hL he a ha d R hR y
  exact hc d R hR (Rotor.turn L a) _ _ (continuous_test β r _ y)
    (Fock.continuous_translation N hr y) _ (norm_factor hρ hr a)
    (fun h => (he a ha h y).le) (hL d R hR _ y) (hn d R hR _ L y).le

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Local
end
