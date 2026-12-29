module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Hole.Tree

/-! An omitted central child removes an entire central window from the terminal transition. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal

open Reference
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Letter.Packet.Field.Hole (power_hole width_clearance)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] {m : ℕ} {K : Channel (width m) A}

theorem transition_remote (hc : Meet.Mixing.Interior K) (ho : (0 : Site) ∉ K.cell)
    (k N : ℕ) (w z : Word A (Tree.combine N (Tree.extent m k)))
    (h : ∀ j, (width m : ℝ) ^ k / 2 ≤ ‖j.val‖ → w j = z j) :
    Tree.transition (Tree.power (Meet.Terminal.rule hc) k) w =
      Tree.transition (Tree.power (Meet.Terminal.rule hc) k) z := by
  unfold Tree.transition
  apply congrArg Law.array
  funext i
  by_cases hi : i.val = 0
  · refine power_hole hc ho k i.val _ _ fun j hj => ?_
    apply h (Tree.grid N (Tree.extent m k) (i, j))
    change (width m : ℝ) ^ k / 2 ≤ ‖width (Tree.extent m k) • i.val + j.val‖
    simpa only [hi, smul_zero, zero_add] using hj
  · apply congrArg (Tree.power (Meet.Terminal.rule hc) k i.val)
    funext j
    apply h (Tree.grid N (Tree.extent m k) (i, j))
    have hw : (width m : ℝ) ^ k ≤ (width (Tree.extent m k) : ℝ) := by
      rw [Tree.width_extent, Nat.cast_pow]
      exact pow_le_pow_right₀ (by exact_mod_cast width_pos m) (Nat.le_succ k)
    exact (div_le_div_of_nonneg_right hw zero_le_two).trans (width_clearance hi j.property)

theorem remote (hc : Meet.Mixing.Interior K) (ho : (0 : Site) ∉ K.cell)
    (k N : ℕ) (g : Word A N → ℝ) (w z : Word A (Tree.combine N (Tree.extent m k)))
    (h : ∀ j, (width m : ℝ) ^ k / 2 ≤ ‖j.val‖ → w j = z j) :
    (Tree.transition (Tree.power (Meet.Terminal.rule hc) k) w).mean g =
      (Tree.transition (Tree.power (Meet.Terminal.rule hc) k) z).mean g :=
  congrArg (fun q : Law (Word A N) => q.mean g) (transition_remote hc ho k N w z h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal
end
