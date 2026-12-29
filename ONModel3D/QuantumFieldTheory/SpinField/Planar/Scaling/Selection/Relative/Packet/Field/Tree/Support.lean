module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Stationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The private rule on a terminal cube ignores every leaf beyond the
original margin. Marginalize those letters before applying the next
rule, so the margin is inherited without a loss at each new depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference Meet MeasureTheory Filter Stress Critical
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine extent grid)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] {m : ℕ} {K : Channel (width m) A} {a Δ : ℝ}

private theorem place {r : ℕ} (i : ↥(box m)) (j : ↥(box r))
    (hi : ‖i.val‖ + 1/2 ≤ (width m:ℝ)*a) :
    ‖(grid m r (i,j)).val‖ + 1/2 ≤ (width (combine m r):ℝ)*a := by
  have hx : (width r:ℝ) = 2*(r:ℝ)+1 := by simp [width]
  have hn : ‖width r • i.val + j.val‖ ≤ (width r:ℝ)*‖i.val‖ + r :=
    (norm_add_le ..).trans (add_le_add (norm_nsmul_le ..) (mem_box_norm.mp j.property))
  have hw := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) (width r))
  change ‖width r • i.val + j.val‖ + 1/2 ≤ _
  rw [Tree.width_combine,Nat.cast_mul]
  linarith only [hn,hw,hx]

theorem power_constant (hc : Mixing.Interior K) (t : ℕ) (i j : Site)
    (w : Word A (extent m t)) :
    Tree.power (Terminal.rule hc) t i w = Tree.power (Terminal.rule hc) t j w := by
  induction t generalizing i j with
  | zero => rfl
  | succ t ih =>
    simp only [Tree.power,Tree.merge]
    exact congrArg (fun f => (Law.array f).bind (Terminal.rule hc i))
      (funext fun d => ih _ _ _)

variable [Nonempty A]

theorem power_margin (hc : Mixing.Interior K) (hm : Margin K a) (t : ℕ)
    (i : Site) (w z : Word A (extent m t))
    (hw : ∀ j, ‖j.val‖ + 1/2 ≤ (width (extent m t):ℝ)*a → w j = z j) :
    Tree.power (Terminal.rule hc) t i w = Tree.power (Terminal.rule hc) t i z := by
  induction t generalizing i with
  | zero =>
    exact hm _ _ fun j hj => hw (Terminal.cell hc j) hj
  | succ t ih =>
    let v (w : Word A (combine m (extent m t))) (d : ↥(box m)) :=
      Tree.power (Terminal.rule hc) t (Tree.child m i d) (Tree.group A m (extent m t) w d)
    have hbind (u : Word A (combine m (extent m t))) :
        Tree.power (Terminal.rule hc) (t+1) i u =
          (Law.array (v u ∘ Terminal.cell hc)).bind K.rule :=
      Sensor.restrict (v u) (Terminal.cell hc) (fun _ _ he => Subtype.ext
        (congrArg (fun d : ↥(box m) => d.val) he)) K.rule
    obtain ⟨D,hD⟩ := hm.restrict
    rw [hbind w,hbind z,hD,hD]
    apply congrArg (fun f => (Law.array f).bind D)
    funext d
    exact ih _ _ _ (fun j _ => hw (grid m _ (Terminal.cell hc d.val,j))
      (place (Terminal.cell hc d.val) j d.property))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
