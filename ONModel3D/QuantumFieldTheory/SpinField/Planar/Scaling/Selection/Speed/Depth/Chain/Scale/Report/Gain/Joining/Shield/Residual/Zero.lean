module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Measured.Reading
import Mathlib.Tactic.Positivity

/-! At the origin every nonempty support disappears in the unnormalized evaluation. No strict lower price or inverse power of the parameter is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw


open Finset
open scoped Classical
open Physical.Stationary.Measured (Resolved)
open Initial (cap)
open Network Network.Flow
open Activation.Record (ceiling)

variable {y r χ a x z : ℝ} {n d : ℕ} {θ : Wide}
    {U : Finset Site} {f g : Finset Site → ℂ}

theorem origin_value (U : Finset Site) (f : Finset Site → ℂ) :
    Translation.Reversal.evaluate (0:ℂ) f U = f ∅ := by
  rw [Translation.Reversal.evaluate,
    sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _)),card_empty,pow_zero,one_smul]
  exact fun V _ hh => by rw [zero_pow ((card_pos.mpr (ne_empty_iff_nonempty.mp hh)).ne'),zero_smul]

theorem origin_resolved (ha : 0 ≤ a) (hg : g ∅ = 1)
    (hx : x = (Translation.Reversal.evaluate (0:ℂ) f U / Translation.Reversal.evaluate (0:ℂ) g U).re)
    (hz : z = (f ∅).re) : Resolved x z (ceiling θ) r n a χ y d := by
  refine Or.inr ?_
  rw [hx,hz,origin_value,origin_value,hg,div_one,sub_self,abs_zero,mul_zero]
  unfold cap ceiling
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
