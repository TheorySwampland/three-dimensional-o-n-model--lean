module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Vacant

/-! The restriction to the empty price list leaves precisely the one observation indexed by the empty word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw


open Finset MeasureTheory
open Network Network.Flow
open Activation.Record (Reading)
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical

variable {κ W : Type} [MeasurableSpace W]
    {F : Frame κ} {η θ : Wide} {X : Finset Site} {C t v : ℝ}
    {M : Activation.Record F W η θ C X} {sites : W → Finset Site}
    {hs : Measurable sites} {R : Reading W} {x : ℕ → N W}


open Activation.Record (atoms spread termPrice)
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (Z : Translation.Tilt A) (ξ : ∀ Y : Finset Site, (↥Y → A) → N W)

theorem vacant_observed {M : Activation.Record F W η θ C Z.zone}
    (h : M.Account (atoms Z 1 ∅ (spread Z ξ) t) sites hs R t)
    (h₀ : ∀ i, N.eval W (ξ ∅ i) (R θ 0) = v) :
    (v:ℂ) = Translation.Reversal.evaluate (t:ℂ)
      (M.readPanel (atoms Z 1 ∅ (spread Z ξ) t) sites hs R t) Z.zone := by
  refine vacant_trial h ?_ ?_
  · intro i
    rw [atoms,powersetCard_eq_empty.mpr (by simp),sum_empty]
  rw [atoms,powersetCard_zero,sum_singleton,Activation.Record.spread_sum]
  simp only [termPrice,Pi.one_apply,prod_empty,mul_one,one_smul,map_sum,_root_.sum_apply,h₀]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
