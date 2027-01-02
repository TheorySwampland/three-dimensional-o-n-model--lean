module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pin.Identity
import Mathlib.Tactic.Positivity

/-! At a fixed order it suffices to bound the errors for individual assignments. The cost depends only on the number of tested letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pin

open MeasureTheory Filter Finset Reference
open Reflect.Readout (Reads)
open scoped Classical Topology
open Metric Real
open Reversal.Monomial (touch conditioned)
open Reversal.Normalize (total total_regular numerator)
open Translation.Attach (sheet)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {M V : Finset Site} (T : Tilt A) {f : Test A} {s K δ : ℝ}
    (G : ℂ → Finset Site → ℂ)
    (L : (↥M → A) → ℂ → Finset Site → ℂ)

set_option maxHeartbeats 700000

theorem jets (hM : M ⊆ T.zone) (hf : Reads M f) (hd : T.Disk δ K)
    (hg : Reversal.Local 0 T.zone G) (h₀ : total T.zone G 0 ≠ 0)
    (hl : ∀ p, Reversal.Local 0 T.zone (L p)) (i : ℕ) :
    jet (T.mean ∅ f) i - jet (estimate T G L f) i =
      ∑ p, f (Translation.complete M p) * jet (gap T G L p) i := by
  have hz : (0:ℂ) ∈ ball 0 δ := mem_ball_self hd.pos
  have h₁ : AnalyticAt ℂ (T.mean ∅ f) 0 := by
    rw [actual T hM hf]
    exact (Reversal.Normalize.numerator_regular T f hd hz).div
      (Reversal.Normalize.partition_regular T hd hz) (T.partition_zero.trans_ne one_ne_zero)
  have h₂ : AnalyticAt ℂ (estimate T G L f) 0 :=
    (total_regular (Reversal.Monomial.combine_regular T (F := f) hd hz hl)).div
      (total_regular hg) h₀
  rw [jet,jet,← Complex.sub_re,← coeff_sub h₁ h₂,identity T G L hM hf]
  refine (jet_sum univ _ (fun p _ => analyticAt_const.mul
    (analytic T G L hd p hg (hl p) h₀)) i).trans (sum_congr rfl fun p _ => ?_)
  exact jet_const _ _ _

theorem bound (hM : M ⊆ T.zone) (hf : Reads M f) (hd : T.Disk δ K)
    (hg : Reversal.Local 0 T.zone G) (h₀ : total T.zone G 0 ≠ 0)
    (hl : ∀ p, Reversal.Local 0 T.zone (L p))
    {i k : ℕ} (hk : M.card ≤ k) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ p, |jet (gap T G L p) i| ≤ ε) :
    |jet (T.mean ∅ f) i - jet (estimate T G L f) i| ≤ (Fintype.card A:ℝ)^k * ε := by
  rw [jets T G L hM hf hd hg h₀ hl,← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ε (fun p _ => ?_)).trans ?_)
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf.pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf.unit _)).trans (he p)
  rw [nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_coe,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α := A)) hk) hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pin
end
