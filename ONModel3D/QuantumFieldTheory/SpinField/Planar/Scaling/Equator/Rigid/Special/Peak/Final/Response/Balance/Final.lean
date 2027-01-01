module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Balance.Blend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Mixed physical prices follow from the sharp zeroth-order price and
a fixed rough polynomial exponent at the higher order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Filter
open QFTInfra.Foundation (Point)
open scoped ContDiff

namespace Balance

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n k m : ℕ} {A B C D K L P R α β ε t z ρ : ℝ} {f : E → ℝ}


variable {a κ U Q Y H M : ℝ} {c x : Point 2}

theorem narrow (hB : 0 < B) (hr : 0 < ρ) (hk : 1 ≤ K) (hL : 1 ≤ L)
    (hC : 1 ≤ C) (he : ε ≤ α) (h : Price m C K α κ a B ρ L c x z) :
    Price m C K ε κ a B ρ L c x z := by
  have hu : 0 ≤ K*scale a B ρ L κ C := by
    have hl := zero_le_one.trans hL
    have hc := zero_le_one.trans hC
    have hp := zero_le_one.trans hk
    unfold scale
    positivity
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (depth_one c) (by linarith only [he])) hu),h.2⟩

theorem final_price (q : Choice C ε P t k) (h : Samples k E A) (ha : 1 ≤ A)
    (hb : 0 < B) (hK : 1 ≤ K) (hH : 1 ≤ H) (hY : 1 ≤ Y) (hr : ρ ∈ Ioc (0:ℝ) 1)
    (hL : 1 ≤ L) (hc : C+P ≤ Q) (hy : Y ≤ Q) (hf : ContDiff ℝ ∞ f)
    (hg : ∀ y, ‖y‖ ≤ 1 → Price (7*m) C K ε κ a B ρ L c x (f y))
    (hd : Polar.High k f (measure a B κ H L Y * exp (P*profile ρ c x)))
    (hn : n ≤ 6) (v : Fin n → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    MixedPrice m Q (2*A*(K+H)) (ε/2) κ a B ρ L c x (iteratedFDeriv ℝ n f 0 v) := by
  have he := band q hb hK hH hY hr hL hc hy hf hg hd
  have hh := blend q h ha he hc hn v hv
  have ht : 2*A*(K+H)*mixedScale a B ρ L κ Q =
      2*A*measure a B κ (K+H) L Q*ρ^(21/10:ℝ) := by
    unfold mixedScale measure unit
    ring
  unfold MixedPrice
  dsimp only
  rw [ht]
  exact hh

end Balance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
