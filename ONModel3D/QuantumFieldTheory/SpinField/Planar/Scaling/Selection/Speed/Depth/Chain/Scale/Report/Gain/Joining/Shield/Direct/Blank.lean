module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Direct.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Branch
import Mathlib.Tactic.Positivity

/-! When the allowed region rejects a retained packet, all its descendants vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct

open Finset
open scoped Classical
open Fair (SlotIndex append Valid degree payment)
open Acceleration.Register (Geometry size support)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (Reading packets mem_packets labels outside restore)
open Translation.Reversal (feeAt)
open Translation.Reversal.Average (branches)
open Turn.Draw (Marked output Choice assemble)

variable {m j N : ℕ} {r u δ H C K : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M₀ M : Finset Site}
    {T : Finset (Finset Site)} {v : Marked} {b b₀ : Reading}
    {J : Finset SlotIndex → ℂ} {L : Finset SlotIndex}

open Translation.Reversal.Direct (descend child)
variable {B : ℝ} {α : ℂ} {w : ℕ → Finset Site → ℂ}
    {cost : Finset Site → ℝ} {D : Finset (Finset Site)}

theorem blank (hb : 0 ≤ B) (hc : ∀ X, 0 ≤ cost X) :
    Translation.Reversal.Direct.Final m H U t w cost B j M D 0 α N := by
  induction N generalizing j M D α with
  | zero =>
    rw [Translation.Reversal.Direct.Final]
    intro T _
    simp only [restore,Pi.zero_apply,mul_zero,norm_zero]
    exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => hc _)
  | succ n ih =>
    rw [Translation.Reversal.Direct.Final]
    intro v _
    have he : descend m H U t j D 0 v = 0 := by
      funext T
      simp [descend,child,Translation.Reversal.Average.pass,Translation.Reversal.mask]
    rw [he]
    exact ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
