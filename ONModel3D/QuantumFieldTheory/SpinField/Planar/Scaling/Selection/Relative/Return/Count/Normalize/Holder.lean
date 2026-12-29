module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Weight

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interpolate the normalized avoidance sum on a fixed pair of
heights with the number of possible endpoint pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Filter Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Equator.Window.Bridge (miss miss_bounds)
open Stress.Fixed.Construction.Displacement

variable {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}

private theorem panel_card {B s : ℕ} (hs : 1 ≤ s) {U : Finset Site} {o : Site} {z : ℤ}
    (hU : U ⊆ move o (box (B*s))) (hu : ∀ x ∈ U, x 0 = z) :
    (U.card:ℝ) ≤ (2*(B:ℝ)+1)^2*(s:ℝ)^2 := by
  have hcard : (U.card:ℝ) ≤ ↑((2*(B*s)+1)^2:ℕ) := Nat.cast_le.mpr (height_card hU hu)
  have h : (2:ℝ)*((B:ℝ)*s)+1 ≤ (2*(B:ℝ)+1)*s := by
    nlinarith only [show (1:ℝ) ≤ s from Nat.one_le_cast.mpr hs]
  refine hcard.trans ?_
  push_cast
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h 2

theorem normalize_power (hν : IsFreeBoundaryState betaChi ν) :
    ∃ κ > (0:ℝ), ∀ β ∈ Set.Ioo (0:ℝ) 1, ∀ B : ℕ, 1 ≤ B → ∃ K > (0:ℝ),
      ∀ s h : ℕ, 1 ≤ s → 1 ≤ h → ∀ {U V : Finset Site} {o p : Site} {z z' : ℤ},
        0 < z → 0 < z' → U ⊆ move o (box (B*s)) → V ⊆ move o (box (B*s)) →
        (∀ x ∈ U, x 0 = z) → (∀ y ∈ V, y 0 = -z') → (∀ x ∈ U, ∀ y ∈ V, (s:ℝ) ≤ ‖y-x‖) →
        ∀ᶠ Λ : Finset Site in atTop,
          (∑ x ∈ U, ∑ y ∈ V, (miss ν (record p h Λ) x y Λ)^β) ≤
            K * (s:ℝ)^4 * ((h:ℝ)/s)^((2+κ)*β) := by
  obtain ⟨κ,hκ,h⟩ := normalize hν
  refine ⟨κ,hκ,fun β hβ B hB => ?_⟩
  obtain ⟨K,hK,h⟩ := h B hB
  let N := (2*(B:ℝ)+1)^4
  let K' := N^(1-β)*K^β
  refine ⟨K',by unfold K' N; positivity,?_⟩
  intro s t hs ht U V o p z z' hz hz' hU hV hu hv hsep
  have hcard : ((U ×ˢ V).card:ℝ) ≤ N*(s:ℝ)^4 := by
    rw [card_product,Nat.cast_mul]
    exact (mul_le_mul (panel_card hs hU hu) (panel_card hs hV hv) (Nat.cast_nonneg _)
      (by positivity)).trans_eq (by unfold N; ring)
  let T := (t:ℝ)/s
  have hT : 0 ≤ T := by unfold T; positivity
  have hS : 0 < (s:ℝ)^4 := by positivity
  filter_upwards [h s t hs ht hz hz' hU hV hu hv hsep] with Λ hΛ
  let F (xy : Site × Site) := miss ν (record p t Λ) xy.1 xy.2 Λ
  have hj := Thermal.Bond.Single.Germ.weighted_power (δ := 1-β) (U ×ˢ V) (fun _ => 1) F
    (fun _ _ => zero_le_one) (fun xy _ => (miss_bounds hν _ xy.1 xy.2 Λ).1)
    (sub_pos.mpr hβ.2) (by linarith only [hβ.1])
  simp only [show 1-(1-β) = β by ring,one_mul,sum_const,nsmul_eq_mul,mul_one,F,sum_product] at hj
  refine hj.trans ?_
  calc
    _ ≤ (N*(s:ℝ)^4)^(1-β) * (K*(s:ℝ)^4*T^(2+κ))^β :=
      mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (sub_nonneg.mpr hβ.2.le))
        (Real.rpow_le_rpow (sum_nonneg fun x _ => sum_nonneg fun y _ => (miss_bounds hν _ x y Λ).1)
          hΛ hβ.1.le) (Real.rpow_nonneg (sum_nonneg fun x _ =>
            sum_nonneg fun y _ => (miss_bounds hν _ x y Λ).1) _) (Real.rpow_nonneg (by positivity) _)
    _ = K'*(s:ℝ)^4*T^((2+κ)*β) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ N) hS.le,
        Real.mul_rpow (mul_nonneg hK.le hS.le) (Real.rpow_nonneg hT _),
        Real.mul_rpow hK.le hS.le,← Real.rpow_mul hT]
      have hpow : ((s:ℝ)^4)^(1-β)*((s:ℝ)^4)^β = (s:ℝ)^4 := by
        rw [← Real.rpow_add hS,sub_add_cancel,Real.rpow_one]
      calc
        _ = K' * (((s:ℝ)^4)^(1-β)*((s:ℝ)^4)^β) * T^((2+κ)*β) := by unfold K'; ring
        _ = _ := by rw [hpow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
