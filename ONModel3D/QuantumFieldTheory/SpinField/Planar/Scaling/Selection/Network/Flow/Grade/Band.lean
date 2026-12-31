module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Draw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Expense
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-! Assign a chain of m marks the m-1 logarithmic intervals between its marks. Taking their union also makes sense on intermediate lists with coincident items. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open QFTInfra.Foundation (Point radius)
open Finset
open scoped Classical

abbrev Bin := Point 2 × ℤ

def level (B t : ℝ) := ⌊Real.logb B t⌋

def band (B : ℝ) (x : Item) : Finset Bin :=
  (Ico (level B x.first) (level B (x.last B))).image (Prod.mk x.center)

def bins (B : ℝ) (w : Family) : Finset Bin :=
  univ.biUnion fun i => band B (w.2 i)

def amount (B : ℝ) (w : Family) : ℕ := (bins B w).card

def total (w : Family) : ℕ := ∑ i, (w.2 i).height

variable {B : ℝ} {x : Item} {w : Family} {z : Bin}

theorem mem_band : z ∈ band B x ↔ x.center = z.1 ∧
    level B x.first ≤ z.2 ∧ z.2 < level B (x.last B) := by
  obtain ⟨v,j⟩ := z
  simp [band,Prod.ext_iff]
  exact and_comm

theorem mem_bins : z ∈ bins B w ↔ ∃ i, z ∈ band B (w.2 i) := by
  simp [bins]

theorem level_mono (hB : 1 < B) {r s : ℝ} (hr : 0 < r) (h : r ≤ s) :
    level B r ≤ level B s :=
  Int.floor_mono (Real.logb_le_logb_of_le hB hr h)

theorem level_step (hB : 1 < B) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    level B (r * B^n) = level B r + n := by
  have hb := one_pos.trans hB
  rw [level,level,Real.logb_mul hr.ne' (pow_ne_zero _ hb.ne'),
    Real.logb_pow,Real.logb_self_eq_one hB,mul_one,Int.floor_add_natCast]

theorem level_last (hB : 1 < B) (x : Item) :
    level B (x.last B) = level B x.first + x.height := by
  cases x with
  | inl _ => exact (add_zero _).symm
  | inr y => exact level_step hB y.2.1.property y.2.2

theorem card_band (hB : 1 < B) (x : Item) : (band B x).card = x.height := by
  have hi : Function.Injective (Prod.mk x.center : ℤ → Bin) :=
    fun _ _ he => congrArg Prod.snd he
  rw [band,card_image_of_injective _ hi,Int.card_Ico,level_last hB]
  omega

theorem amount_le (hB : 1 < B) (w : Family) : amount B w ≤ total w := by
  refine card_biUnion_le.trans ?_
  simp only [total,card_band hB,le_refl]

theorem total_le (w : Family) : total w ≤ count w.2 := by
  refine sum_le_sum fun i _ => ?_
  cases w.2 i with
  | inl _ => exact le_rfl
  | inr _ => exact Nat.le_succ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
