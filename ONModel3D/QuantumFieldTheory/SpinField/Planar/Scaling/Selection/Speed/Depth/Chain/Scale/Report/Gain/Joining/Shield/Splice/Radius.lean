module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cell.Bulk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Draw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Discreteness of the period prevents a protected item from occupying almost a whole site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open MeasureTheory Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join mem_nodes)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Local (site)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {u r v b K s r' : ℝ} {X U B C : Finset Site} {i : Site} {j : Item}
    {w z p : Flow.Family}

def Short (F : Frame κ) (r : ℝ) (w : Flow.Family) :=
  ∀ i, F.protect*(w.2 i).last F.ratio.val ≤ r/4

theorem lattice (hw : F.Tuned w) (i : Fin w.1) :
    ∃ a : ℤ, (w.2 i).last F.ratio.val = F.period^a := by
  rw [Item.last_eq]
  exact Room.power_mul (Room.power_first hw i) (Room.power_ratio F _)

theorem discrete {A x : ℝ} (ha : 1 ≤ A) (hA : 4*A ≤ F.period)
    (hr : ∃ n : ℤ, r = F.period^n) (hx : ∃ n : ℤ, x = F.period^n)
    (h : A*F.period^3*x < r) : A*F.period^3*x ≤ r/4 := by
  obtain ⟨n,rfl⟩ := hr
  obtain ⟨j,rfl⟩ := hx
  have he : A*F.period^3*F.period^j = A*F.period^(3+j:ℤ) := by
    rw [zpow_add₀ F.period_pos.ne',mul_assoc]
    norm_num
  rw [he] at h ⊢
  have hi : 3+j < n := by
    by_contra! hi
    exact h.not_ge ((zpow_le_zpow_right₀ F.period_gt.le hi).trans
      (le_mul_of_one_le_left (zpow_pos F.period_pos _).le ha))
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  calc
    _ = 4*A*F.period^(3+j:ℤ) := by ring
    _ ≤ F.period * F.period^(3+j:ℤ) :=
      mul_le_mul_of_nonneg_right hA (zpow_pos F.period_pos _).le
    _ = F.period^((1:ℤ)+(3+j)) := by rw [zpow_add₀ F.period_pos.ne' (1:ℤ),zpow_one]
    _ ≤ _ := zpow_le_zpow_right₀ F.period_gt.le (by omega)

theorem short {A : ℝ} (hp : F.protect = A*F.period^3)
    (ha : 1 ≤ A) (hA : 4*A ≤ F.period) (hr : ∃ n : ℤ, r = F.period^n)
    (hu : u ≤ r) (hw : Carrier F u r X w) : Short F r w := by
  intro i
  obtain ⟨x,_,hx⟩ := hw.2.2 i
  rw [hp] at hx ⊢
  exact discrete ha hA hr (lattice hw.2.1 i)
    ((lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg _)) hx).trans_le hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
