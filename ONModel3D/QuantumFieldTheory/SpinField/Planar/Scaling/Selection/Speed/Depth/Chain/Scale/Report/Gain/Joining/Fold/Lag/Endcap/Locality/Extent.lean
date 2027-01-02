module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Locality.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose a volume multiplier for the displaced insertion and its entire support. The starting diameter is absorbed independently of the logarithmic depth multiplier. -/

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

open Meet (PositiveScale)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)

theorem volume (hm : 1 < width m) (G : ℝ) :
    ∀ᶠ C : ℕ in atTop, 1 ≤ C ∧ ∀ᶠ j : ℕ in atTop,
      exp (G*j) + ((j^2:ℕ):ℝ) ≤ size m (C*j) := by
  have h := Nat.one_lt_cast (α := ℝ) |>.mpr hm
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt h).eventually_ge_atTop (exp G),
    eventually_ge_atTop 1] with C hC hc
  refine ⟨hc,?_⟩
  filter_upwards [fit hm hc 1,eventually_ge_atTop 2] with j hj hj'
  have hz : 2 ≤ C*j := hj'.trans (Nat.le_mul_of_pos_left _ hc)
  have hu : j^2 ≤ width m^j := by
    refine le_trans ?_ hj
    rw [pow_one,thickness]
    refine le_trans ?_ ((Nat.le_mul_of_pos_left _ (by decide : 0 < 32)).trans
      (Nat.le_mul_of_pos_left _ (width_pos m)))
    exact (Nat.pow_le_pow_left (le_max_of_le_right (Nat.le_mul_of_pos_left _ hc)) _).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have hv : exp (G*j) ≤ (width m:ℝ)^(C*j) := by
    rw [pow_mul,mul_comm,exp_natCast_mul]
    exact pow_le_pow_left₀ (exp_pos _).le hC j
  have hh : j^2 ≤ width m^(C*j) :=
    hu.trans (Nat.pow_le_pow_right hm.le (Nat.le_mul_of_pos_left _ hc))
  rw [size,Nat.cast_mul,Nat.cast_pow (width m)]
  refine (add_le_add hv (show ((j^2:ℕ):ℝ) ≤ (width m:ℝ)^(C*j) by exact_mod_cast hh)).trans ?_
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) (by positivity)

theorem moved {G : ℝ} {c : Site} (hc : ‖c‖ ≤ exp (G*j))
    (hv : exp (G*j) + ((j^2:ℕ):ℝ) ≤ size m (C*j)) :
    StatisticalMechanics.move c (box (j^2)) ⊆ domain m (C*j) := by
  intro x hx
  refine mem_box_norm.mpr ((norm_le_norm_sub_add x c).trans ?_)
  rw [add_comm]
  exact (add_le_add hc ((mem_move_box ..).mp hx)).trans hv

theorem radius {l : Filter ℕ} {w : ℕ → ℝ} (hw : PositiveScale l w)
    {E : ℝ} (hE : 1 ≤ E) (m : ℕ) :
    ∀ᶠ s in l, ∀ j : ℕ, (start m j:ℝ) ≤ (width m:ℝ)^j * exp (E*Meet.window w s) := by
  have hp : 0 < E := zero_lt_one.trans_le hE
  filter_upwards [(tendsto_exp_atTop.comp (hw.window_top.const_mul_atTop hp)).eventually_ge_atTop
    ((16*(1+11*width m):ℕ):ℝ)] with s hs j
  rw [start,extentBox,← Nat.mul_assoc,Nat.cast_mul,Nat.cast_pow,mul_comm]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Locality
end
