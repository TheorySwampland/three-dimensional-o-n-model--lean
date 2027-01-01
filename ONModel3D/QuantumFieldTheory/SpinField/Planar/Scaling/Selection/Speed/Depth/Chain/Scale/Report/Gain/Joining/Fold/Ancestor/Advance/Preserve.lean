module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Entire
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Product

/-! Transport a full direction-valued test through the exact reverse equation on its native width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

namespace Advance

open Reference
open Recovery.Letter (Word)
open Update.Power (Pair)
open Reverse (Test)
open Marginal

variable {A : Type} [Fintype A] {s d n : ℕ}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Update.Power (update extract update_form)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Jet (point layers source term)
open Marginal.Field (linear_last omit_last)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A} {q : ℕ → Letters A} {κ : ℝ}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
    (Y : Jet.Field q) (F : Jet.Law A s) (j : ℕ)

local notation "p₀" => positive (hq j) hκ
local notation "p₁" => positive (hq (j+1)) hκ
local notation "u" => point hκ hq Y F j

theorem outside_constant (ht : K.push (q j) = q (j+1)) (f : Test A s) :
    coeff 0 (weighted (Update.average p₁ s) (fun d => F d (j+1))
      (Posterior.projection hc p₀ u (le_refl s) (fun z => C (f z)))) =
      Update.average p₀ s f := by
  have h := (patch hc p₀ p₁ u f 0).coefficient
  have hw := Update.Power.weight_power (Nat.zero_le (0^2)) 0
  simp only [pow_zero,mul_one,ite_true] at hw
  rw [sum_range_one] at h
  simp only [coupled_zero hc p₀ p₁ ht,extract,smul_eq_mul,← sum_mul,hw,one_mul] at h
  exact h

theorem preserve (ht : K.push (q j) = q (j+1)) (k : ℕ)
    (he : ∀ n < k, Interior.defect hc hκ hq (F n) (layers hκ hq Y n) j =
      (Jet.source hc hκ hq Y F n j).2) (g : Word A s → Direction) :
    coeff k (weighted (Update.average p₁ s) (fun d => F d (j+1))
      (Posterior.projection hc p₀ u (le_refl s) g)) =
    coeff k (weighted (Update.average p₀ s) (fun d => F d j) g) := by
  rw [projected_terms,weighted_terms _ _ g]
  refine sum_congr rfl fun i _ => ?_
  cases hd : k-i with
  | zero =>
    rw [weighted_zero (Update.average p₀ s)]
    simp only [coeff_zero_eq_constantCoeff_apply,constantCoeff_C]
    simpa only [coeff_zero_eq_constantCoeff_apply] using
      outside_constant hc hκ hq Y F j ht (fun z => coeff i (g z))
  | succ d =>
    rw [weighted_real (Update.average p₀ s)]
    exact entire hc hκ hq Y F j ht d (he d (by omega)) _

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
