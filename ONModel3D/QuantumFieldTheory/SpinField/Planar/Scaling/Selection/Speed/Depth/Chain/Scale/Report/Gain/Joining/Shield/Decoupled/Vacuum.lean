module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Axis

/-! The empty reversed activity in the numerator retains the complete forward reading. It need not be one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start (Operation weightedRead)
open Translation.Reversal (evaluate)

variable {W : Finset Site → Type} [∀ X, MeasurableSpace (W X)] {θ : Wide}
    {U : Finset Site} {t : ℝ}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : ℕ → ℕ → ℕ → G →ₗ[ℝ] ℝ}
    {P : ℕ → ℕ → ℕ → ℕ → G} {R : ℕ → Operation G}
    {T : ∀ X, Reading (W X)} {x : ∀ X, ℕ → N (W X)}

theorem panel_vacuum {w : W ∅}
    (h₀ : x ∅ 0 = vacuum θ w) (hx : ∀ k, x ∅ (k+1) = 0) (t : ℝ) :
    panel T θ x t ∅ = (series (T ∅) θ (vacuum θ w) t : ℂ) := by
  simp only [panel,divided,card_empty,Nat.zero_add]
  rw [tsum_eq_single 0]
  · rw [pow_zero,mul_one,h₀,continuation_real]
  intro i hi
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  simp only [hx,continuation,map_zero,_root_.zero_apply,Complex.ofReal_zero,zero_mul,tsum_zero]

theorem empty_re {w : W ∅}
    (h₀ : x ∅ 0 = vacuum θ w) (hx : ∀ k, x ∅ (k+1) = 0) (t : ℝ) :
    (panel T θ x t ∅).re = series (T ∅) θ (vacuum θ w) t := by
  rw [panel_vacuum h₀ hx,Complex.ofReal_re]

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
