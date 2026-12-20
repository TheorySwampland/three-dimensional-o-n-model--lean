module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Envelope
import ONModel3D.StatisticalMechanics.PhaseDiagram.SignOrder

/-! Frozen sign laws with ordered signed exterior values, os/vector/patch.md,
lines 41–45. Only the interior amplitudes are required to be nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Amplitude (value energy w w_pos mass mass_pos prob)
open Replacement (Below signAt reverse sum_reverse)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)

variable {D : Finset Site} {β : ℝ} {z y : Site → ℝ}

private theorem ordered_value (hi : ∀ x ∈ D, 0 ≤ z x ∧ z x = y x)
    (ho : ∀ x ∉ D, z x ≤ y x) (b c : Sign.Assignment D) (x : Site) :
    value z (b ⊓ c) x = min (value z b x) (value y c x) ∧
    value y (b ⊔ c) x = max (value z b x) (value y c x) := by
  by_cases hx : x ∈ D
  · have hm : Monotone (fun s : Bool => z x * sign s) := by
      intro s t h
      apply mul_le_mul_of_nonneg_left _ (hi x hx).1
      rcases h.eq_or_lt with he | hl
      · rw [he]
      · obtain ⟨hs, ht⟩ := Bool.lt_iff.mp hl
        norm_num [hs, ht, sign]
    simp only [value, signAt, dite_eq_left hx, ← (hi x hx).2, Pi.inf_apply, Pi.sup_apply]
    exact ⟨hm.map_min, hm.map_max⟩
  · simp only [value, signAt, dite_eq_right hx, mul_one, min_eq_left (ho x hx),
      max_eq_right (ho x hx), and_self]

theorem prob_order (hβ : 0 ≤ β) (hi : ∀ x ∈ D, 0 ≤ z x ∧ z x = y x)
    (ho : ∀ x ∉ D, z x ≤ y x) :
    Below (fun b : Sign.Assignment D => prob β z b) (fun b => prob β y b) := by
  have hw (b c : Sign.Assignment D) :
      w β z b * w β y c ≤ w β z (b ⊓ c) * w β y (b ⊔ c) := by
    simp only [w, ← Real.exp_add, Real.exp_le_exp, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hβ
    simp only [energy, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    have hs := ordered_value hi ho b c e.1
    have ht := ordered_value hi ho b c (target e)
    rw [hs.1, hs.2, ht.1, ht.2]
    exact Sign.pair_rearrange _ _ _ _
  intro F hF
  simp only [prob, ← mul_div_assoc, ← Finset.sum_div]
  exact (div_le_div_iff₀ (mass_pos β D z) (mass_pos β D y)).mpr
    (Sign.ordered_weighted_sums (w_pos _ _) (w_pos _ _) hw hF)

def withExterior (D : Finset Site) (z : Site → ℝ) (c : ℝ) (x : Site) : ℝ :=
  if x ∈ D then z x else c

theorem prob_neg (β : ℝ) (D : Finset Site) (z : Site → ℝ) (b : Sign.Assignment D) :
    prob β (withExterior D z (-1)) b = prob β (withExterior D z 1) (reverse b) := by
  have hv (c : Sign.Assignment D) (x : Site) :
      value (withExterior D z (-1)) c x = -value (withExterior D z 1) (reverse c) x := by
    by_cases hx : x ∈ D
    · simp only [value, withExterior, ite_eq_left hx, signAt, dite_eq_left hx, reverse]
      cases c ⟨x,hx⟩ <;> simp [sign]
    · simp [value, withExterior, signAt, hx]
  have hw (c : Sign.Assignment D) :
      w β (withExterior D z (-1)) c = w β (withExterior D z 1) (reverse c) := by
    simp only [w, energy, hv, neg_mul_neg]
  rw [prob, prob, mass, mass, ← sum_reverse (fun c : Sign.Assignment D =>
    w β (withExterior D z 1) c)]
  simp only [hw]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
end
