module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Timelike.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Translate
import Mathlib.Tactic.NormNum

/-! One backward boost converts the gap between the temporal and
spatial translates to a horizontal displacement. Both rows return
by the same one-parameter subgroup. -/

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

open Rigid.Special.Axis.MagneticNet.Null (translate)

theorem parallel (S : Space G T V) (t : ℝ) (x : H) :
    translation T (plane (bridge t))
      (W (exp (-log 2)) (translation T (plane (offset t)) x)) =
      W (exp (-log 2)) (clock T t x) := by
  have he : clock T t x =
      T.op (t • unit - plane (offset t)) (T.op (plane (offset t)) x) := by
    change T.op (t • unit) x =
      (T.op (t • unit - plane (offset t)) * T.op (plane (offset t))) x
    rw [← T.add,sub_add_cancel]
  rw [he,(translate S.covariant S.fixed S.spectrum).1 _ (Real.exp_pos _),coincidence]
  rfl

theorem small (S : Space G T V) (h : Speed G T) (hr : 0 < r)
    (ht : r+|t| ≤ 1/64) (X : Row.self B) :
    Inside G (1/32) (translation T (plane (offset t)) (scaling h (log r) (X.val G.vacuum))) ∧
      Inside G (1/32) (clock T t (scaling h (log r) (X.val G.vacuum))) := by
  have hx := (inside X).dilate S h (log r)
  rw [Real.exp_log hr,mul_one] at hx
  exact ⟨hx.spatial S (lengths hr ht).1,hx.temporal S (ht.trans (by norm_num))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Timelike
end
