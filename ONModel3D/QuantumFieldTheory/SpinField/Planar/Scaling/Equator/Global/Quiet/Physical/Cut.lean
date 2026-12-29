module

public import UniqueCFT.Entropy.Pulse.Increment
import Mathlib.Tactic.Linarith

/-! Cutting a base into two separated halves converts one conditional
charge into an alternating sum of four finite mutual informations.
Only the absolute information at the largest corner is required. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {Ω : H} {A T K L : VonNeumannAlgebra H}

theorem four (hΩ : ‖Ω‖ = 1)
    (hk : Approximable K) (hl : Approximable L) (ha : Approximable A) (ht : Approximable T)
    (hka : Apart K A) (hlt : Apart L T)
    (hd : Apart (join K A) (join L T)) (hf : FiniteInfo Ω (join K A) (join L T)) :
    chargeAt Ω (join K L) (join (join K L) A) T ≠ ⊤ ∧
    (chargeAt Ω (join K L) (join (join K L) A) T).toReal =
      mutualInfo Ω (join K A) (join L T) - mutualInfo Ω K (join L T) -
        mutualInfo Ω (join K A) L + mutualInfo Ω K L := by
  have : Nontrivial H := ⟨Ω,0,by intro h; simp [h] at hΩ⟩
  have he := hk.arm_split hΩ ha hl ht hka
    (hd.mono (le_join_left ..) (le_join_left ..)) (hd.mono (le_join_left ..) (le_join_right ..))
    (hd.mono (le_join_right ..) (le_join_left ..)) (hd.mono (le_join_right ..) (le_join_right ..)) hlt
  have h₀ := hf.swap hΩ hd
  have h₁ := h₀.mono hΩ (le_join_left ..) le_rfl
  rw [h₀.charge_eq hΩ hk (hl.join_of_apart ht hlt) ha hka hd,
    h₁.charge_eq hΩ hk hl ha hka (hd.mono le_rfl (le_join_left ..)),change,change] at he
  have hn := (ENNReal.add_ne_top.mp (he ▸ ENNReal.ofReal_ne_top)).2
  refine ⟨hn,?_⟩
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hn,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (h₀.mutual_mono hΩ (le_join_left ..))),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (h₁.mutual_mono hΩ (le_join_left ..)))] at hr
  rw [mutual_swap hΩ hd,mutual_swap hΩ (hd.mono (le_join_left ..) le_rfl),
    mutual_swap hΩ (hd.mono le_rfl (le_join_left ..)),
    mutual_swap hΩ (hd.mono (le_join_left ..) (le_join_left ..))]
  linarith only [hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
