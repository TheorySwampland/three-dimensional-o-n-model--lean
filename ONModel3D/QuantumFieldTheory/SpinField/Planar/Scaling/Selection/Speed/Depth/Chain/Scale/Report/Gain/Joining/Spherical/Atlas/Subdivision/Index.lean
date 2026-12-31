module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Cell
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A product decomposition of all children of a fixed facet.
The second factor records the midpoint offsets in parent units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Filter Finset Real
open scoped Topology Classical

variable {n b : ℕ}

def subdivide (n b : ℕ) : Fin (2*n) × Fin b ≃ Fin (2*(n*b)) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_assoc ..))

theorem subdivide_val (x : Fin (2*n)) (y : Fin b) :
    (subdivide n b (x,y)).val = y.val + b * x.val := rfl

def offset (i : Fin b) : ℝ := ((i.val:ℝ)+1/2) / b - 1/2

theorem offset_bound (i : Fin b) : |offset i| ≤ 1/2 := by
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hu : (i.val:ℝ)+1 ≤ b := by exact_mod_cast i.isLt
  have hl : 0 ≤ (i.val:ℝ) := Nat.cast_nonneg _
  rw [offset,abs_le]
  constructor <;> field_simp <;> linarith

theorem tick_subdivide (x : Fin (2*n)) (y : Fin b) :
    tick (subdivide n b (x,y)) - tick x = offset y / n := by
  have hn : 0 < n := by have := x.isLt; omega
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) y.isLt
  rw [tick,tick,subdivide_val,offset]
  push_cast
  field_simp
  ring

namespace Cell

abbrev Digit (b : ℕ) := Fin 3 → Fin b

def child (u : Cell n) (i : Digit b) : Cell (n*b) :=
  (u.1,u.2.1,fun j => subdivide n b (u.2.2 j,i j))

def split (n b : ℕ) : Cell n × Digit b ≃ Cell (n*b) where
  toFun p := child p.1 p.2
  invFun v := ((v.1,v.2.1,fun j => ((subdivide n b).symm (v.2.2 j)).1),
    fun j => ((subdivide n b).symm (v.2.2 j)).2)
  left_inv p := by simp [child]
  right_inv v := by simp [child]

def parent (_hb : 0 < b) (v : Cell (n*b)) : Cell n := ((split n b).symm v).1

theorem parent_child (hb : 0 < b) (u : Cell n) (i : Digit b) :
    parent hb (child u i) = u :=
  congrArg Prod.fst ((split n b).symm_apply_apply (u,i))

theorem child_injective (n b : ℕ) :
    Function.Injective (fun p : Cell n × Digit b => child p.1 p.2) := (split n b).injective

theorem fiber (hb : 0 < b) (u : Cell n) :
    {v : Cell (n*b) | parent hb v = u}.ncard = b^3 := by
  have he : {v : Cell (n*b) | parent hb v = u} = Set.range (child (b := b) u) := by
    ext v
    obtain ⟨⟨w,i⟩,rfl⟩ := (split n b).surjective v
    change parent hb (child w i) = u ↔ ∃ j, child u j = child w i
    rw [parent_child hb]
    exact ⟨fun h => ⟨i,by rw [h]⟩,fun ⟨j,h⟩ =>
      (congrArg Prod.fst ((split n b).injective (show (split n b) (u,j) = (split n b) (w,i) from h))).symm⟩
  have hi : Function.Injective (child (b := b) u) :=
    fun i j h => congrArg Prod.snd ((split n b).injective (show (split n b) (u,i) = (split n b) (u,j) from h))
  rw [he,Set.ncard_range_of_injective hi,Nat.card_eq_fintype_card]
  simp [Digit]

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
