module

public import ONModel3D.StatisticalMechanics.Cylinder.Compression.Local
public import ONModel3D.StatisticalMechanics.Cylinder.Compression.Central
public import ONModel3D.StatisticalMechanics.Cylinder.Smoothing.Stability

/-! Uniform approximation of the smoothed character, after averaging
over transverse Gaussian rotations, by the scalar shift times the
smoothed stabilizer character. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Compression

open Filter MeasureTheory
open Restriction (H)
open Smoothing (average)
open Rotor (orbital)
open scoped InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r n : ℕ} {ρ c B ε : ℝ}

theorem limit (N : ℕ+) (n : ℕ) (hρ : 0 < ρ) (hr : 0 < r) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ L : ℕ+ in atTop, ∀ (d : ℕ+) (R : Action N d), IsType R →
      DegreeLE R (B * Real.sqrt L.val) → ∀ c : ℝ, HasCasimir R c → ∀ g : GroupO N,
        ‖LinearMap.trace ℂ _ (orbital L r ρ R * average (Smoothing.kernel N n) R * R g) -
          (Real.exp (-(r:ℝ) * shift ρ c L) : ℂ) *
            LinearMap.trace ℂ _ (average (Smoothing.kernel N n) R * R g)‖ ≤ ε :=
  local_limit N n (Module.finrank ℂ (Smoothing.space N n)) (Smoothing.constant_nonneg N n)
    (fun _ _ hR => ⟨Smoothing.rank_bound n hR, fun _ hx => Smoothing.stable hR hx⟩)
    hρ hr hB hε

theorem uniform (N : ℕ+) (n : ℕ) (hρ : 0 < ρ) (hr : 0 < r) (hB : 0 < B) (hε : 0 < ε) :
    Uniformly N B fun L _ R c _ => ∀ h : H N,
      ‖LinearMap.trace ℂ _ (orbital L r ρ R * average (Smoothing.kernel N n) R * R h.val) -
        (Real.exp (-(r:ℝ) * shift ρ c L) : ℂ) *
          LinearMap.trace ℂ _ (average (Smoothing.kernel N n) R * R h.val)‖ ≤ ε := by
  filter_upwards [limit N n hρ hr hB hε] with L hL _ d R hR hD c hc _ _ h
  exact hL d R hR hD c hc h.val

theorem averaged (N : ℕ+) (n : ℕ) (hρ : 0 < ρ) (hr : 0 < r) (hB : 0 < B) (hε : 0 < ε) :
    Uniformly N B fun L _ R c _ => ∀ h : H N,
      ‖(∫ a, LinearMap.trace ℂ _ (R (Rotor.turn L a * h.val) * average (Smoothing.kernel N n) R)
          ∂Rotor.law N r ρ) -
        (Real.exp (-(r:ℝ) * shift ρ c L) : ℂ) *
          LinearMap.trace ℂ _ (R h.val * average (Smoothing.kernel N n) R)‖ ≤ ε := by
  filter_upwards [limit N n hρ hr hB hε] with L hL _ d R hR hD c hc _ _ h
  rw [rotated_integral hR, commute hR n h]
  exact hL d R hR hD c hc h.val

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Compression
end
