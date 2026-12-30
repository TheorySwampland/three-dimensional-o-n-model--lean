module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Even
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The gap exponents are chosen at the reference law before the ratio and the desired height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Critical
open Eliminate (low)

variable {Q : FieldLaw 2} {Δ γ γe B D r : ℝ}

/-- Two exponents and their strict spectral margins. -/
structure Margin (Q : FieldLaw 2) (Δ γ γe : ℝ) : Prop where
  positive : 0 < γ
  small : γ < 1
  even : 1 < γe
  upper : γe < 2
  gap : ∃ δ, γ < δ ∧ low Q Δ δ = low Q Δ 0
  gap_even : ∃ p, γe < p ∧ p < 2*Δ

theorem margin (s : Spectrum Q Δ) (hΔ : 1/2 < Δ) :
    ∃ γ γe, Margin Q Δ γ γe := by
  obtain ⟨δ,hδ,he⟩ := Height.band_eq s.system 0
  obtain ⟨γ,hγ,hγ'⟩ := exists_between (lt_min hδ zero_lt_one)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hγ'
  obtain ⟨p,hp,hp'⟩ := exists_between (by linarith only [hΔ] : 1 < 2*Δ)
  obtain ⟨γe,h₃,h₄⟩ := exists_between hp
  exact ⟨γ,γe,hγ,h₂,h₃,by linarith only [h₄,hp',s.small],
    ⟨δ,h₁,he δ hδ.le (by rw [zero_add])⟩,⟨p,h₄,hp'⟩⟩

theorem Margin.rates (h : Margin Q Δ γ γe) (hB : 1 < B) (hD : 2 ≤ D)
    (hr : r < (B⁻¹)^D) : (B⁻¹)^D < 1 ∧ r < (B⁻¹)^γ ∧ r < (B⁻¹)^γe := by
  have hb := inv_pos.mpr (one_pos.trans hB)
  have hb' := inv_lt_one_of_one_lt₀ hB
  refine ⟨Real.rpow_lt_one hb.le hb' (by linarith only [hD]),?_,?_⟩
  · exact hr.trans (Real.rpow_lt_rpow_of_exponent_gt hb hb'
      (by linarith only [hD,h.small]))
  exact hr.trans (Real.rpow_lt_rpow_of_exponent_gt hb hb' (h.upper.trans_le hD))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
