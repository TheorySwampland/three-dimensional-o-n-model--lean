module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Annulus.Margin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! All translated parent centers stay in the same fine window, with one or two axial displacements. -/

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

namespace Raised

variable (h : Raised K g j ρ a a')
include h

theorem shifted (hs : ‖a'.1‖ + (a'.2.1:ℝ) + 2*(width m:ℝ) ≤ Layout.smallBox m (j+1))
    (hoff : ‖a'.1-width m • a.1‖ ≤ 2*(width m:ℝ))
    (hl : width m*a.2.1 ≤ a'.2.1) :
    Position m (j+1) (diameter ρ a') (width m • (a.1 + Survey.axis a.2.1)) := by
  refine ⟨h.place.room,h.place.upper,?_,h.place.large⟩
  rw [smul_add]
  have hv : ‖width m • a.1‖ ≤ 2*(width m:ℝ)+‖a'.1‖ :=
    (norm_le_norm_sub_add _ a'.1).trans (add_le_add (by rwa [norm_sub_rev]) le_rfl)
  have hu : ‖width m • Survey.axis a.2.1‖ ≤ (a'.2.1:ℝ) := by
    refine (norm_nsmul_le ..).trans ?_
    rw [Magnet.norm_axis]
    exact_mod_cast hl
  exact (norm_add_le ..).trans ((add_le_add hv hu).trans (by linarith only [hs]))

theorem axis (hu : a'.2.1 ≤ width m*width m^(j+1)) (hl : width m*a.2.1 ≤ a'.2.1) :
    Position m (j+1) (diameter ρ a') (width m • Survey.axis a.2.1) := by
  refine ⟨h.place.room,h.place.upper,(norm_nsmul_le ..).trans ?_,h.place.large⟩
  rw [Magnet.norm_axis]
  exact_mod_cast hl.trans (hu.trans (Nat.mul_le_mul_right (width m^(j+1))
    (by omega : width m ≤ 1+9*width m)))

theorem double (hu : a'.2.1 ≤ width m*width m^(j+1)) (hl : width m*a.2.1 ≤ a'.2.1) :
    Position m (j+1) (diameter ρ a')
      (width m • (Survey.axis a.2.1 + Survey.axis a.2.1)) := by
  refine ⟨h.place.room,h.place.upper,(norm_nsmul_le ..).trans ?_,h.place.large⟩
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (Nat.cast_nonneg _)).trans ?_
  rw [Magnet.norm_axis,mul_add]
  have hh : width m * a.2.1 ≤ width m * width m^(j+1) := hl.trans hu
  have ht := Nat.add_le_add hh hh
  rw [← Nat.add_mul _ _ (width m^(j+1))] at ht
  exact_mod_cast ht.trans (Nat.mul_le_mul_right _ (by omega : width m+width m ≤ 1+9*width m))

end Raised

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
