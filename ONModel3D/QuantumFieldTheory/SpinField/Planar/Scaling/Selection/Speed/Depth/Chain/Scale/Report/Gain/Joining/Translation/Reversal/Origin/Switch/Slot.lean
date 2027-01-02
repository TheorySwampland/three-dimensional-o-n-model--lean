module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Coarse.Linked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Coarse.Value
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Separate the fixed cost of the top box from the per-site cost of a linked initial cover. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course

open Network Network.Flow Finset
open Precision.Circuit
open Precision (Activity)
open Precision.Raise (shrinkCost)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Real (exp)
open scoped Classical

variable {κ B : Type} [Fintype B] {F : Frame κ} {u r H δ : ℝ} {m a : ℕ}
    (C : Course F B m a u r H δ) {K : ℝ}

def siteRate (F : Frame κ) (η : Wide) (r K : ℝ) (m : ℕ) :=
  (Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ)^3 * max 1 (shrinkCost F η r * K) * exp 1

def baseRate (k : ℕ) :=
  C.finalCharge k 1 * (Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ)^26

theorem base_nonneg (k : ℕ) : 0 ≤ C.baseRate k :=
  mul_nonneg (C.finalCharge_nonneg _ zero_le_one) (pow_nonneg (Nat.cast_nonneg _) _)

def topRate (k : ℕ) :=
  C.baseRate k * Board.startSize F B (r*(1/2+δ)) r C.η

theorem start_nonneg (F : Frame κ) (B : Type) [Fintype B] (u r : ℝ) (η : Wide) :
    0 ≤ Board.startSize F B u r η := by
  rw [Board.startSize,Activity.size]
  exact sum_nonneg fun _ _ => norm_nonneg _

theorem top_nonneg (k : ℕ) : 0 ≤ C.topRate k :=
  mul_nonneg (C.base_nonneg _) (start_nonneg ..)

theorem site_one (F : Frame κ) (η : Wide) (r K : ℝ) (m : ℕ) :
    1 ≤ siteRate F η r K m := by
  have hw : (1:ℝ) ≤ Stress.Fixed.Construction.Mesh.Root.Block.width m := by exact_mod_cast (Nat.succ_le_of_lt (width_pos m))
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hw) (le_max_left _ _))
    (Real.one_le_exp zero_le_one)

theorem charge_cover (k : ℕ) (U : Finset Site) (h : Activity.size C.W ≤ K)
    {x : ℝ} (hx : 0 ≤ x) :
    C.finalCharge k 1 * C.coverCharge U U.card x * exp U.card ≤
      C.baseRate k * (siteRate F C.η r K m)^U.card * x := by
  have hr : 0 < r := C.scheme.geometry.step
  have hs : C.slotPrice ≤ shrinkCost F C.η r * K :=
    mul_le_mul_of_nonneg_left h (by unfold shrinkCost; positivity)
  have h₁ : (max 1 C.slotPrice)^U.card ≤ (max 1 (shrinkCost F C.η r * K))^U.card :=
    pow_le_pow_left₀ (zero_le_one.trans (le_max_left ..)) (max_le_max le_rfl hs) _
  have hp := C.finalCharge_nonneg k (zero_le_one : (0:ℝ) ≤ 1)
  rw [coverCharge,Coarse.weighted]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by positivity)) hp)
    (Real.exp_pos _).le) ?_
  rw [baseRate,siteRate,mul_pow,mul_pow,← pow_mul,← Real.exp_natCast_mul,mul_one]
  exact le_of_eq (by ring)

theorem charge_linked (k : ℕ) (U : Finset Site) (h : Activity.size C.W ≤ K) :
    C.finalCharge k 1 * C.linkedPrice U U.card * exp U.card ≤
      C.topRate k * (siteRate F C.η r K m)^U.card := by
  rw [topRate,mul_right_comm (C.baseRate k)]
  exact C.charge_cover k U h (start_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
