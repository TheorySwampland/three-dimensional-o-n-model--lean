module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Finite.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Gate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Retain the true annulus thickness when the word was positioned on a larger geometric window. Its anchor and depth fit a fixed multiple of the measured scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Finite

open Critical Filter Finset Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Survey (shell thickness district Index stop extentBox)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j J B k : ℕ}
    {K : Channel (width m) A} {p : List Signal.Mark} {S : Finset Site}
    {i b : Index p}
local notation "H₀" => thickness 4 j
local notation "Y₀" => shell m g H₀
local notation "w₀" => p.get i
variable (hj₀ : j ≤ J) (hJ : J ≤ 2*j) (hr : Expense.Record K g J p)
    (h : Survey.sites K (shell m g (thickness 4 j)) p ⊆ S)

theorem position (a : Signal.Mark) (hp : ‖a.1‖ ≤ (Layout.smallBox m J:ℝ)) :
    ‖Strip.anchor m g j a‖ ≤ (extentBox m J:ℝ) := by
  let r := Survey.blocks m g H₀ a
  let z := Strip.anchor m g j a
  have hn : ‖center 0 r z - a.1‖ ≤ (r:ℝ) := by
    rw [norm_sub_rev,center,zero_add]
    exact mem_box_norm.mp (Survey.hub_close a)
  have hu := (norm_le_norm_sub_add (center 0 r z) a.1).trans (add_le_add hn hp)
  have he := Block.center_dist 0 r z 0
  rw [show center 0 r 0 = 0 by simp [center],dist_zero_right,sub_zero] at he
  have hv : ‖z‖ ≤ (Layout.smallBox m J:ℝ)+1 := by
    refine le_of_mul_le_mul_left ?_ (show 0 < (width r:ℝ) from Nat.cast_pos.mpr (Block.width_pos r))
    refine he.ge.trans (hu.trans ?_)
    rw [mul_add,mul_one]
    exact (add_comm ..).le.trans (add_le_add
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.mpr (Block.width_pos r)))
      (Nat.cast_le.mpr (by unfold width; omega)))
  have hm := Block.width_pos m
  have hsum : Layout.smallBox m J + 1 ≤ extentBox m J := by
    unfold Layout.smallBox extentBox
    refine (Nat.add_le_add_left (one_le_pow₀ hm : 1 ≤ width m^J) _).trans ?_
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  exact hv.trans (by exact_mod_cast hsum)

include hr hj₀

theorem depth (i : Index p) :
    width m * (g * H₀) ≤ (p.get i).2.1 :=
  (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (show max 1 j ≤ max 1 (J) by omega) 4))).trans (hr.parcel.gaps.2.2.2 i).1

include hJ in
theorem limit (i : Index p) : stop m g H₀ (p.get i).2.1 + 1 ≤ J := by
  have hj := hr.large
  have hb := hr.base
  have hj' : 1 ≤ j := by omega
  have ht := (Survey.dimensions hb hr.positive (Layout.Room.positive j) (depth hj₀ hr i)).1
  have he : width m ≤ g*H₀ := by
    rw [thickness,max_eq_right hj']
    exact (show width m ≤ j by omega).trans ((le_self_pow₀ hj' (by decide : 4 ≠ (0:ℕ))).trans
      (Nat.le_mul_of_pos_left _ hr.positive))
  by_contra! hn
  have hi := Nat.pow_lt_pow_right hb hn
  have hu := hr.upper i
  rw [mul_comm (width m)] at hu
  exact hi.not_ge (Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ he).trans (ht.trans hu)) (Block.width_pos _))

omit hj₀ in
include hJ in
theorem extent (hB : 2 * Layout.budget m 1 ≤ B) :
    (extentBox m (J) : ℝ) ≤ exp (B*(j:ℝ)) := by
  refine (Layout.extent_le m 1 (show 1 ≤ J by have := hr.large'; omega)).trans
    (Real.exp_le_exp.mpr ?_)
  have ht : Layout.budget m 1 * (J) ≤ B*j := by
    refine (Nat.mul_le_mul_left _ (show J ≤ 2*j by omega)).trans ?_
    rw [← Nat.mul_assoc,Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_right _ hB
  exact_mod_cast ht

include hJ in
theorem indexed (i : Index p) (hB : 2 * Layout.budget m 1 ≤ B)
    (hs : S ⊆ box (Probe.size B j)) :
    Strip.Range B j (stop m g H₀ (p.get i).2.1) H₀ (Strip.anchor m g j (p.get i)) S := by
  have hj := hr.large'
  have hj' : 1 ≤ j := by omega
  have h₁ : 2 ≤ B := by unfold Layout.budget at hB; omega
  have he := extent hJ hr hB
  refine ⟨hs,?_,(limit hj₀ hJ hr i).trans ((show J ≤ 2*j by omega).trans
    (Nat.mul_le_mul_right _ h₁)),?_,(position _ (hr.position i).center_le).trans he⟩
  · rw [thickness,max_eq_right hj']
    exact Nat.pow_le_pow_right hj' (by decide)
  have hv := (Nat.le_mul_of_pos_left H₀ hr.positive).trans
    (Nat.le_mul_of_pos_left _ (Block.width_pos m))
  exact (Nat.cast_le.mpr (hv.trans ((depth hj₀ hr i).trans ((hr.upper i).trans
    (Nat.mul_le_mul_right _ (by omega : width m ≤ 1+11*width m)))))).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Finite
end
