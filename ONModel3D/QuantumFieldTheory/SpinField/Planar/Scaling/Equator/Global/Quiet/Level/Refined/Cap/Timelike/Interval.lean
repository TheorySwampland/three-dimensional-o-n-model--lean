module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Timelike.Move
import Mathlib.Tactic.NormNum

/-! Throughout the open interval, the rows can be chosen in the
same unit disk. Their endpoint vectors are prescribed independently
of the chosen representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Timelike

open UniqueCFT.Geometry.Wedge (Point boost Motion Translation conjugate mem_conjugate)
open UniqueCFT.Geometry.Pulse (plane position time)
open UniqueCFT.Modular.Inclusion (Ground Kinematics boostAt boostAt_eq)
open UniqueCFT.Modular.Table (translation translate_eq)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open Rigid.Special.Axis.Dilation (Space Speed core unit core_open core_mono)
open Thermal.Dose.Transport.Physical (clock scaling disk disk_dilate)
open Real (exp log)
open Set Metric

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {x y : H} {a t r b : ℝ} {p : Point} {w : ℂ}

local notation "B" => planeNet G.net (ball 0 1)
local notation "W" => boostAt G.vacuum (G.net.cut 0)

open UniqueCFT.Modular (unitary_zero unitary_add)

theorem trajectory (K : Kinematics G) (hx : Inside G (1/32) x) :
    ∃ Y : ℝ → Row.self B,
      (∀ s ∈ window, (Y s).val G.vacuum = W (exp s) (W (exp (-log 2)) x)) ∧
      (Y 0).val G.vacuum = W (exp (-log 2)) x ∧
      (Y (log 2)).val G.vacuum = x ∧ Inside G (1/2) (W (exp (-log 2)) x) := by
  have h (s : ℝ) : ∃ Z : Row.self B, s ∈ window →
      Z.val G.vacuum = W (exp (s-log 2)) x := by
    by_cases hs : s ∈ window
    · obtain ⟨Z,hZ⟩ := (hx.transport K hs).row (by norm_num)
      exact ⟨Z,fun _ => hZ⟩
    exact ⟨0,fun h => (hs h).elim⟩
  choose Y hY using h
  refine ⟨Y,fun s hs => ?_,?_,?_,?_⟩
  · have he : W (exp (s-log 2)) = W (exp s) * W (exp (-log 2)) := by
      simp only [boostAt_eq G.base,Real.log_exp,sub_eq_add_neg,unitary_add]
    rw [hY _ hs,he]
    rfl
  · rw [hY _ start,zero_sub]
  · rw [hY _ finish,sub_self,boostAt_eq G.base,Real.log_exp,unitary_zero]
    rfl
  simpa only [zero_sub] using hx.transport K start

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Timelike
end
