module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Selected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Common
import Mathlib.Tactic.Positivity

/-! Extract all homogeneous coordinates from the same moving ball. Both the lag and the column may vary with the selected time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter

open Filter Asymptotics Finset Meet Selection.Path Selection.Path.Series
open Move
open scoped Topology

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l : Filter ℕ} {w : ℕ → ℝ}
    {k b : ℕ} {d : ℕ → X} {D : ℕ → Family ℕ X Y}
open Actual.Update.Power (weightCost weightCost_nonneg)

theorem interpolate {m n N : ℕ} (hw : PositiveScale l w) (hk : k ≠ 0)
    (P Q : Family (ℕ × ℕ) X Y) (hm : n ≤ m)
    (he : ∀ᶠ s in l, ∀ i ≤ depth w b s, ∀ y, ‖y‖ ≤ w s →
      ‖(Q (s,i)).partialSum (m+1) y - (P (s,i)).partialSum (m+1) (d s+y)‖ ≤ w s^(N+n)) :
    OnWindow l w k n N b (fun s x i =>
      Q (s,i) n (fun _ => x) - Move.rebase P (d ∘ Prod.fst) m (s,i) n (fun _ => x)) := by
  let C := ((m:ℝ)+1)^n * weightCost m n
  have hC : 0 ≤ C := mul_nonneg (by positivity) (weightCost_nonneg ..)
  refine ⟨C,hC,?_⟩
  filter_upwards [hw.pos,he] with s hs ht x i hi
  let V := Q (s,i) - Move.rebase P (d ∘ Prod.fst) m (s,i)
  have hx : ‖NormedSpace.normalize x‖ ≤ 1 := by
    by_cases h : x = 0
    · simp [h]
    exact (NormedSpace.norm_normalize h).le
  have hV : ‖V n (fun _ => NormedSpace.normalize x)‖ ≤ C*w s^N := by
    apply Whitney.extract_bound V _ hm _ hs hx
    intro y hy
    have hh : V.partialSum (m+1) y = (Q (s,i)).partialSum (m+1) y -
        (P (s,i)).partialSum (m+1) (d s+y) :=
      Whitney.difference (fun t => P (t,i)) (fun t => Q (t,i)) d s m y
    rw [hh]
    exact ht i hi y hy
  change ‖V n (fun _ => x)‖ ≤ _
  have hh := Whitney.diagonal V (NormedSpace.normalize x) ‖x‖ n
  rw [NormedSpace.norm_smul_normalize] at hh
  rw [hh,norm_smul,norm_mul,Real.norm_of_nonneg (pow_nonneg hs.le N)]
  refine le_trans ?_ (le_mul_of_one_le_right (mul_nonneg hC (by positivity))
    (Real.one_le_exp_iff.mpr (mul_nonneg (lag_rate_pos hk).le (Nat.cast_nonneg i))))
  rw [← mul_assoc,mul_comm _ ‖‖x‖^n‖]
  exact mul_le_mul_of_nonneg_left hV (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter
end
