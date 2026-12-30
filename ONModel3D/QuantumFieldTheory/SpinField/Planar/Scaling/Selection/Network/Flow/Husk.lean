module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Ladder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A centered magnetic point with its own unit, read by an outer word
across a chain of marked spheres. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Critical.Interaction (Kernel)
open Mobius.Table (Kit Sound run)

namespace Frame

variable {κ : Type*} (F : Frame κ) (N : Tuning κ)

/-- The separation required at the inner end of the chain. -/
def Soft : Prop := F.protect^2 * (F.finer N.soft).val < (F.finer N.core).val

/-- The step from a centered magnetic point to the first mark. -/
def innerUnit (n : ℕ) : Spacing := (F.sink n (F.core N unit)).2

/-- The unit of the point below the first mark. -/
def leafUnit (n : ℕ) : Spacing := (resize (F.finer N.soft) (F.sink n unit)).2

def pointChain (i : Fin F.ends.count) (c : Fin 2) (n : ℕ) : Family :=
  F.husk N (F.sample N i c,n)

theorem innerUnit_val (n : ℕ) :
    (F.innerUnit N n).val = (F.ratio.val^n)⁻¹ * (F.finer N.core).val := by
  change F.ratio.val^(-(n:ℤ)) * ((F.finer N.core).val * 1) = _
  rw [zpow_neg,zpow_natCast,mul_one]

theorem leafUnit_val (n : ℕ) :
    (F.leafUnit N n).val = (F.ratio.val^n)⁻¹ * (F.finer N.soft).val := by
  change (F.finer N.soft).val * (F.ratio.val^(-(n:ℤ)) * 1) = _
  rw [zpow_neg,zpow_natCast,mul_one,mul_comm]

theorem summit_innerUnit (n : ℕ) : F.summit (F.innerUnit N n) n = (F.core N unit).2 := by
  refine Subtype.ext ?_
  change (F.innerUnit N n).val * F.ratio.val^n = (F.finer N.core).val * 1
  rw [F.innerUnit_val,mul_right_comm,inv_mul_cancel₀ (pow_ne_zero n F.ratio.property.ne'),one_mul,mul_one]

theorem pointChain_eq (i : Fin F.ends.count) (c : Fin 2) (n : ℕ) :
    F.pointChain N i c n = join (F.topWord i (F.summit (F.innerUnit N n) n))
      (join (ring (0,F.innerUnit N n) n) (leaf ((0,F.leafUnit N n),c))) := by
  rw [summit_innerUnit]
  rfl

theorem count_pointChain (i : Fin F.ends.count) (c : Fin 2) (n : ℕ) :
    count (F.pointChain N i c n).2 = n := by
  have h : count (leaf ((0,F.leafUnit N n),c)).2 = 0 := Finset.sum_eq_zero fun _ _ => rfl
  rw [F.pointChain_eq,count_join,count_join,count_ring,topWord,Pattern.count_at,h,zero_add,add_zero]

theorem size_pointChain (i : Fin F.ends.count) (c : Fin 2) (n : ℕ) :
    (F.pointChain N i c n).1 ≤ (F.ends.outer i).size + (1 + 1) := by
  rw [F.pointChain_eq]
  exact Nat.add_le_add_left (Nat.add_le_add_right (card_ring (0,F.innerUnit N n) n) _) _

end Frame

theorem allLegs_leaf (Δ : ℝ) (t : Spacing) (c : Fin 2) :
    allLegs (fieldAt Δ) (leaf ((0,t),c)) = t.val^Δ • MvPolynomial.X (c,0) := by
  change (∏ _ : Fin 1, if (0:ℕ) = 0 then fieldAt Δ (0,t,c) else 1) = _
  rw [Fin.prod_univ_one,ite_eq_left rfl]
  rfl

namespace Fit

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {ε Δ : ℝ} {K : Kernel 2} {k : Kit κ}
    (h : Fit F) (hs : F.Soft N)
include h hs

theorem leaves (n : ℕ) :
    F.protect * (F.leafUnit N n).val < (F.innerUnit N n).val / F.protect := by
  rw [F.leafUnit_val,F.innerUnit_val,lt_div_iff₀ h.pos]
  calc
    _ = (F.ratio.val^n)⁻¹ * (F.protect^2 * (F.finer N.soft).val) := by ring
    _ < _ := mul_lt_mul_of_pos_left hs (inv_pos.mpr (pow_pos F.ratio.property _))

theorem leaf_small (n : ℕ) : (F.leafUnit N n).val ≤ (F.innerUnit N n).val :=
  (le_mul_of_one_le_left (F.leafUnit N n).property.le h.one).trans
    ((h.leaves hs n).le.trans (div_le_self (F.innerUnit N n).property.le h.one))

theorem point_scene (i : Fin F.ends.count) (c : Fin 2) (n : ℕ) :
    Scene F.protect F.ratio.val (0,F.innerUnit N n) n
      (F.topWord i (F.summit (F.innerUnit N n) n)) (leaf ((0,F.leafUnit N n),c)) := by
  refine h.scene i _ n (fun _ => rfl)
    (fun {i j} h => absurd (Subsingleton.elim (α := Fin 1) i j) h) fun _ => ?_
  change radius ((0 : Point 2) - 0) + F.protect * (F.leafUnit N n).val < _
  rw [sub_zero,Mobius.Table.radius_zero,zero_add]
  exact h.leaves hs n

theorem span_pointChain (hε : ε ≤ 1) (hε₁ : ε*4 ≤ F.ends.unit.val)
    (hε₂ : ε*(F.finer N.core).val ≤ (F.finer N.soft).val)
    (i : Fin F.ends.count) (c : Fin 2) (n : ℕ) :
    Span F.ratio.val ε (F.innerUnit N n).val (4*((F.innerUnit N n).val * F.ratio.val^n))
      (F.pointChain N i c n) := by
  rw [F.pointChain_eq]
  refine (h.span_top hε₁ i (F.summit (F.innerUnit N n) n)).join
    ((Span.ring F.ratio_ge hε _ n).join ?_)
  intro j
  refine ⟨(h.leaf_small hs n).trans ((F.summit_ge (F.innerUnit N n) n).trans
    (le_mul_of_one_le_left (F.summit _ _).property.le (by norm_num))),Or.inl ⟨?_,?_⟩⟩
  · exact Mobius.Table.radius_zero.trans_le (F.innerUnit N n).property.le
  · change ε * (F.innerUnit N n).val ≤ (F.leafUnit N n).val
    rw [F.innerUnit_val,F.leafUnit_val,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hε₂ (inv_nonneg.mpr (pow_nonneg F.ratio.property.le _))

theorem pointChain [Fintype κ] (hk : Sound K Δ k F.protect F.ratio.val)
    (i : Fin F.ends.count) (c : Fin 2) (n : ℕ) :
    reference K Δ k F.protect F.ratio.val (F.pointChain N i c n) = Mobius.Table.value K
      (Mobius.Table.stretch Δ (F.summit (F.innerUnit N n) n).val ((F.ends.outer i).product Δ F.ends.unit) *
        run K Δ k F.ratio.val 0 (F.innerUnit N n).val n
          ((F.leafUnit N n).val^Δ • MvPolynomial.X (c,0))) := by
  rw [F.pointChain_eq,(h.point_scene hs i c n).read_middle hk,segment,Frame.topWord,
    Pattern.allLegs_at,allLegs_leaf]

end Fit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
