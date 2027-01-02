module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Successor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The starting annulus contains the entire ordinary observation box. Its diameter uses the original depth, while the report thickness uses the larger volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Locality

open Critical Filter Finset Real TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Relay.Layout (Placed domain size)
open Survey (extentBox thickness)
open scoped Classical Topology

variable {m C N j g n₀ : ℕ}

def start (m j : ℕ) := 16 * extentBox m j

theorem width_le (m j : ℕ) : width m^j ≤ extentBox m j :=
  Nat.le_mul_of_pos_left _ (by omega)

theorem first (m j : ℕ) : width m^j ≤ start m j :=
  (width_le m j).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem within (u : Placed m N (C*j) (start m j) 0) :
    box (extentBox m j) ⊆ TreeJet.Layout.inner m ((C*j)^N) (start m j) 0 := by
  intro x hx
  apply u.room.within
  rw [sub_zero,start,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [mem_box_norm.mp hx,Nat.cast_nonneg (α := ℝ) (extentBox m j)]

theorem fit (hm : 1 < width m) (hc : 1 ≤ C) (N : ℕ) :
    ∀ᶠ j in atTop, width m * (32*thickness 4 ((C*j)^N)) ≤ width m^j := by
  have hh := Survey.fits one_pos (Nat.one_lt_cast (α := ℝ) |>.mpr hm)
    (32*C^(N*4)) (N*4)
  filter_upwards [hh,eventually_ge_atTop 1] with j h hj
  have hz : 1 ≤ (C*j)^N := one_le_pow₀ (Nat.mul_pos hc hj)
  rw [thickness,max_eq_right hz,← pow_mul,mul_pow,← mul_assoc 32]
  rw [thickness,max_eq_right hj,mul_one,← Nat.cast_pow,Nat.floor_natCast] at h
  exact h

theorem placed (hm : 1 < width m) (hc : 1 ≤ C) (hN : 1 ≤ N) (n₀ : ℕ) :
    ∀ᶠ j in atTop, n₀ ≤ start m j ∧ Placed m N (C*j) (start m j) 0 := by
  filter_upwards [fit hm hc N,(tendsto_pow_atTop_atTop_of_one_lt hm).eventually_ge_atTop n₀,
    eventually_ge_atTop (25*width m),eventually_ge_atTop (16*(1+11*width m))]
    with j h hh hj h₀
  have hC := Nat.le_mul_of_pos_left j hc
  refine ⟨hh.trans (first ..),hN,hj.trans hC,⟨hm,h.trans (first ..)⟩,?_⟩
  rw [norm_zero,zero_add,start,extentBox,← Nat.mul_assoc,size]
  exact Nat.cast_le.mpr (Nat.mul_le_mul (h₀.trans hC) (Nat.pow_le_pow_right hm.le hC))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Locality
end
