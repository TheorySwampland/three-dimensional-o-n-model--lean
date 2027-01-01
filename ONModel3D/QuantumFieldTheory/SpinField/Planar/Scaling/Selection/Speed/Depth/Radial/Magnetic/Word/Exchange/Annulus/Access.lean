module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Annulus.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Lift a single parent and displace a child by the corresponding axial distance, keeping the child inside the four-block input radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

set_option maxHeartbeats 1200000

open Critical Filter Finset Real Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Survey (extentBox thickness shell Index stop ring)
open Layout (budget diameter inner outer)
open Expense (Position pointKernel)
open Recovery.Layer.Band.Tree (extent combine)
open Selection.Return.Local.Digit.Hole (ancestor)
open Meet.Erase (inputs)
open scoped Classical Topology

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m g j d t H : ℕ} {K : Channel (width m) A}
    {p u x : Site} {a a' : Signal.Mark} {ρ : Spacing}
    {P : Kernel (↥(box (extentBox m j)) → A) I}
    {V : Kernel (↥(box (extentBox m j)) → A) J}
local notation "S" => box (extentBox m j)
local notation "B" => budget m 1
local notation "c" => Entry.cost 1 j
local notation "D" => (inner m j d p : Set Site)

namespace Annulus

theorem parent_letter (hc : Meet.Mixing.Interior K) {z : Site}
    (h : Position m j d (width m • z)) :
    Entry.Single K j c S {y | ‖y-width m • z‖ ≤ 4*(width m:ℝ)} (0,{z}) :=
  letter (a := (z,0,0)) hc h (by simp)

theorem child_point (z : Position m j d p) (hx : ‖x-p‖ ≤ 4*(width m:ℝ)) :
    x ∈ box (extentBox m j) :=
  z.window (Expense.Position.narrow (z.offset hx))

theorem axis_mul (b n : ℕ) : b • Survey.axis n = Survey.axis (b*n) := by
  funext i
  by_cases hi : i = 0
  · subst i; simp [Survey.axis]
  simp [Survey.axis,Pi.single_eq_of_ne hi]

theorem axial_offset {s r : ℕ} (hl : width m*s ≤ r) (hu : r < width m*(s+1)) :
    ‖Survey.axis r-width m • Survey.axis s‖ ≤ (width m:ℝ) := by
  rw [axis_mul,Magnet.axis_distance,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hl)),
    sub_le_iff_le_add']
  rw [← Nat.cast_add,Nat.cast_le]
  rw [Nat.mul_add,Nat.mul_one] at hu
  omega

theorem offset (hoff : ‖a'.1-width m • a.1‖ ≤ 2*(width m:ℝ))
    (hl : width m*a.2.1 ≤ a'.2.1) (hu : a'.2.1 < width m*(a.2.1+1)) :
    ‖a'.1+Survey.axis a'.2.1-width m • (a.1+Survey.axis a.2.1)‖ ≤ 4*(width m:ℝ) := by
  rw [smul_add,add_sub_add_comm]
  refine (norm_add_le ..).trans ((add_le_add hoff (axial_offset hl hu)).trans ?_)
  linarith only [Nat.cast_nonneg (α := ℝ) (width m)]

end Annulus

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
