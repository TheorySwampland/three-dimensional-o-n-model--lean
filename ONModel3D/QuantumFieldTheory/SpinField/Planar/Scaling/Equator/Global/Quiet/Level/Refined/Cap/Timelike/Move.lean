module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Timelike.Inside
public import UniqueCFT.Geometry.Pulse.PlaneShift
import Mathlib.Tactic.Linarith

/-! Localize both translations and the complete boost path in
concentric disks of the original vacuum net. -/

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

open UniqueCFT.Geometry.Pulse (position_add_plane time_add_plane)
open Rigid.Special.Axis.Dilation (position_shift time_shift)

namespace Inside

theorem spatial (hx : Inside G r x) (S : Space G T V) (hr : r+‖w‖ ≤ b) :
    Inside G b (translation T (plane w) x) := by
  refine hx.move (S.fixed _) ?_
  rw [disk,disk,translate_eq S.covariant]
  refine G.net.mono ?_
  rintro _ ⟨p,hp,rfl⟩
  change ‖position p‖ + |time p| < r at hp
  change ‖position (p+plane w)‖ + |time (p+plane w)| < b
  rw [position_add_plane,time_add_plane]
  linarith only [hp,norm_add_le (position p) w,hr]

theorem temporal (hx : Inside G r x) (S : Space G T V) (hr : r+|t| ≤ b) :
    Inside G b (clock T t x) := by
  change Inside G b (translation T (t • unit) x)
  refine hx.move (S.fixed _) ?_
  rw [disk,disk,translate_eq S.covariant]
  refine G.net.mono ?_
  rintro _ ⟨p,hp,rfl⟩
  change ‖position p‖ + |time p| < r at hp
  change ‖position (p+t • unit)‖ + |time (p+t • unit)| < b
  rw [position_shift,time_shift]
  linarith only [hp,abs_add_le (time p) t,hr]

theorem transport (hx : Inside G (1/32) x) (K : Kinematics G) (ha : a ∈ window) :
    Inside G (1/2) (W (exp (a-log 2)) x) := by
  refine hx.move ?_ ?_
  · rw [boostAt_eq G.base,UniqueCFT.Modular.unitary_vacuum]
  rw [disk,disk,K.boost_image _ (Real.exp_pos _) _ (core_open _)]
  exact G.net.mono (boosted ha)

end Inside

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Timelike
end
