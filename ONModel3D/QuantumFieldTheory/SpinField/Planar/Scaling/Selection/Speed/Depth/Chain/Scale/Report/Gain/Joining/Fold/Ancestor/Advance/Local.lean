module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Preserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Response

/-! Bound the one-step reverse error in a local test without a factor of the outer solution width. -/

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

open Real (exp)
open Posterior (projection crop Envelope)
variable {M r k a : ℕ} {B D c : ℝ}

theorem local_error (ht : K.push (q j) = q (j+1))
    (he : ∀ n < k, Interior.defect hc hκ hq (F n) (layers hκ hq Y n) j =
      (Jet.source hc hκ hq Y F n j).2)
    (hr : 0 < r) (hB : 1 ≤ B) (hD : 0 < D) (hc' : 0 < c)
    (hf : ∀ d < k, Reverse.Cost (q (j+1)) r a B (F d (j+1)))
    (hn : n ≤ M) (hs : M ≤ s) (g : Word A n → Direction)
    (hg : ∀ i, M ≤ i → i < s → ∀ h : n ≤ i,
      Posterior.Envelope (q (j+1)) k r (D*exp (-(2*c*i)))
        (projection hc p₀ u (Nat.le_succ_of_le h) g -
          crop (Nat.le_succ i) (projection hc p₀ u h g))) :
    |coeff k (weighted (Update.average p₀ s) (fun d => F d j) (crop (hn.trans hs) g)) -
      coeff k (weighted (Update.average p₁ s) (fun d => F d (j+1))
        (crop hs (projection hc p₀ u hn g)))| ≤
      ((k:ℝ)+1)*(D*(B*(2^a*Reverse.mass a c*exp (-(c*M))))) := by
  rw [← preserve hc hκ hq Y F j ht k he]
  exact cut_response hc p₀ p₁ hr hB hD hc' hf u hn hs g hg

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
