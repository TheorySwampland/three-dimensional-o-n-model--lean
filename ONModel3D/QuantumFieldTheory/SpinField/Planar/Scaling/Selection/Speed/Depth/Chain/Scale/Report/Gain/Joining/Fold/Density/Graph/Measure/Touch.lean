module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Touch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal.Read
import Mathlib.Tactic.Positivity

/-! A marked old label at a touched position stays outside the entire registered prefix of a terminal arm. The one-step gap is paid by the physical ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure


open Network Network.Flow
open QFTInfra.Foundation (Point radius)
variable {κ : Type} {F : Frame κ} {R : ℝ} {j : ℕ}

open Flow.Mark.Tree (nodes mem_nodes)
open Critical (Spacing)
variable {v : Flow.Family} {q : Sphere} {r c : Spacing} {n n₀ : ℕ}

theorem clearance (hF : 0 ≤ F.protect)
    (he : Room.Entry F.protect F.ratio.val q c v)
    (hd : R ≤ q.2.val) (i : Item) (hi : i ∈ nodes v) (ht : (q,i) ∈ Flow.Touches F.protect) :
    R < radius (i.center - q.1) := by
  obtain ⟨a,rfl⟩ := mem_nodes.mp hi
  exact (hd.trans (le_add_of_nonneg_right
    (mul_nonneg hF (mul_nonneg c.property.le (v.2 a).first_pos.le)))).trans_lt (he.avoid a ht.1)

theorem prefix_bound (hB : 4 ≤ F.ratio.val) (hn : n₀ < n)
    (hq : Signal.step F j * Relay.Layout.level F.ratio r n = q.2) :
    4 * (Signal.step F j * Relay.Layout.level F.ratio r n₀).val ≤ q.2.val := by
  rw [← hq]
  let x := Signal.step F j
  have ha := F.ratio_ge
  have he : 4*F.ratio.val^n₀ ≤ F.ratio.val^n :=
    (mul_le_mul_of_nonneg_right hB (pow_nonneg F.ratio.property.le _)).trans
      ((pow_succ' F.ratio.val n₀).symm.trans_le (pow_le_pow_right₀ ha hn))
  change 4*(x.val*(F.ratio.val^n₀*r.val)) ≤ x.val*(F.ratio.val^n*r.val)
  rw [mul_left_comm,← mul_assoc 4]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he r.property.le) x.property.le

theorem untouched (hF : 0 ≤ F.protect) (hB : 4 ≤ F.ratio.val) (hn : n₀ < n)
    (hq : Signal.step F j * Relay.Layout.level F.ratio r n = q.2)
    (he : Room.Entry F.protect F.ratio.val q c v)
    (i : Item) (hi : i ∈ nodes v) (ht : (q,i) ∈ Flow.Touches F.protect) :
    4 * (Signal.step F j * Relay.Layout.level F.ratio r n₀).val < radius (i.center - q.1) :=
  clearance hF he (prefix_bound hB hn hq) i hi ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
