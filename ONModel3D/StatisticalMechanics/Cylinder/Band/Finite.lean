module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Response
import Mathlib.Tactic

/-! The finite-period bound for one component. Only the axial moment
is used, at a distance no larger than the actual displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open Finset
open Increment (wave)
open FixedCenter.Large.Spectrum (angle)

variable {N L : ℕ+} {n d e : ℕ} [NeZero n] {β δ u v : ℝ} {a : ℕ →₀ ℝ}

theorem response_le (hβ : 0 ≤ β) (hL : Even L.val) (hd : d ≤ L.val)
    (hδ : 0 < δ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hA : ∀ θ, |wave a θ| ≤ u)
    (hB : ∀ θ, Real.sin θ ^ 2 ≤ δ → |wave a θ| ≤ v)
    (i : Fin N) (k : ℕ) (y : ZMod L.val) :
    |response L n β i d y a| ≤
      v + (u / (4*δ)^k) * finiteMoment L β i k d n := by
  let X (h : ZMod n) := mode L β i d 0 h
  have hn (h : ZMod n) : 0 ≤ X h := mode_nonneg hβ hL hd i h
  have hx : ∑ h, X h ≤ 1 := by
    unfold X
    rw [sum_mode]
    exact site_le _ _ _
  rw [response_eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ h, X h * (v + u / (4*δ)^k * (4*Real.sin (angle h)^2)^k) := by
        refine sum_le_sum fun h _ => ?_
        rw [abs_mul]
        exact mul_le_mul (mode_abs hβ hL hd i y h) (wave_bound hδ hu hv hA hB k _)
          (abs_nonneg _) (hn h)
    _ = (∑ h, X h) * v + u / (4*δ)^k * finiteMoment L β i k d n := by
        rw [finiteMoment_eq,sum_mul,mul_sum,← sum_add_distrib]
        refine sum_congr rfl fun h _ => ?_
        unfold X
        ring
    _ ≤ _ := add_le_add_left (mul_le_of_le_one_left hv hx) _

theorem finiteMoment_mono (hβ : 0 ≤ β) (hL : Even L.val)
    (hd : d ≤ e) (he : 2*e ≤ L.val) (i : Fin N) (k : ℕ) :
    finiteMoment L β i k e n ≤ finiteMoment L β i k d n :=
  cross_mono hβ hL (continuous_profile L n i k) hd he

theorem response_bound (hβ : 0 ≤ β) (hL : Even L.val) (hd : d ≤ e) (he : 2*e ≤ L.val)
    (hδ : 0 < δ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hA : ∀ θ, |wave a θ| ≤ u)
    (hB : ∀ θ, Real.sin θ ^ 2 ≤ δ → |wave a θ| ≤ v)
    (i : Fin N) (k : ℕ) (y : ZMod L.val) :
    |response L n β i e y a| ≤
      v + (u / (4*δ)^k) * finiteMoment L β i k d n :=
  (response_le hβ hL (by omega : e ≤ L.val) hδ hu hv hA hB i k y).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (finiteMoment_mono hβ hL hd he i k)
      (by positivity)) _)

theorem finiteMoment_zero (L : ℕ+) (β : ℝ) (i : Fin N) (d : ℕ) :
    finiteMoment L β i 0 d n ≤ 1 := by
  simp only [finiteMoment_eq,pow_zero,mul_one,sum_mode]
  exact site_le _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
