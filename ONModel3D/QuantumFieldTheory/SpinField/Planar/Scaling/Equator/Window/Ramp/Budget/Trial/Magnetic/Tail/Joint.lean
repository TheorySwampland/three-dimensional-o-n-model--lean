module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Tail.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Tail.Radius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A product bound uniform in the number of tested magnetic windows -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Signs.Tail

variable {m : Tag → ℝ} {B : Tag → Tag → ℝ} {A S : Finset Tag} {q : ℕ}
    {μ : Channel.State}

theorem Small.signed_power (h : Small A m B q) (hw : WordBound μ A m B)
    (hB : ∀ i j, B i j = B j i) (hs : S ⊆ A) (hne : S.Nonempty)
    (y : ↥S → Relay.Bit) :
    (∫ σ, signed S y σ ^ (q * S.card) ∂μ.toMeasure) ≤ (3 / 4 : ℝ) ^ (q * S.card) := by
  let : Nonempty (Index S) := ⟨(⟨hne.choose,hne.choose_spec⟩,0)⟩
  have ht := sum_moment hw hB (source S) (fun x => x.2)
    (fun x => Relay.answer (y x.1) x.2) (fun x => hs x.1.property)
    (fun x => Relay.abs_answer _ _) (q * S.card)
    (h.first_nonneg hs) (h.second_nonneg hs) (by norm_num) (h.average hs hne)
  simp only [signed,mul_pow,integral_const_mul]
  apply le_trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht) (by positivity))
  rw [← mul_pow]
  have hn : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hne).ne'
  refine le_of_eq (congrArg (· ^ (q * S.card)) ?_)
  simp only [Index,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_ofNat]
  field_simp
  ring

def rate (q : ℕ) : ℝ := 4 * (3 / 4 : ℝ) ^ q

theorem rate_nonneg (q : ℕ) : 0 ≤ rate q := by unfold rate; positivity

theorem Small.large_bound (h : Small A m B q) (hw : WordBound μ A m B)
    (hB : ∀ i j, B i j = B j i) (hs : S ⊆ A) (hq : Even q) :
    (∫ σ, large S q σ ∂μ.toMeasure) ≤ rate q ^ S.card := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp [large]
  have hi (y : ↥S → Relay.Bit) :
      Integrable (fun σ => signed S y σ ^ (q * S.card)) μ.toMeasure :=
    ((continuous_signed S y).pow _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have ht : (∫ σ, large S q σ ∂μ.toMeasure) ≤
      ∫ σ, ∑ y : ↥S → Relay.Bit, signed S y σ ^ (q * S.card) ∂μ.toMeasure :=
    integral_mono ((continuous_large S q).integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_finsetSum _ fun y _ => hi y) (large_le hne q hq)
  rw [integral_finsetSum _ (fun y _ => hi y)] at ht
  apply (ht.trans (sum_le_sum fun y _ => h.signed_power hw hB hs hne y)).trans
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,show Fintype.card Relay.Bit = 4 by decide,
    Fintype.card_coe,Nat.cast_pow,Nat.cast_ofNat,rate,mul_pow,pow_mul]

end Signs.Tail

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
