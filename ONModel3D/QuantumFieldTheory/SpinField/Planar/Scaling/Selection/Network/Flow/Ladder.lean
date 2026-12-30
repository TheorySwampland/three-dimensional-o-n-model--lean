module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Far
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Place ladders between two templates and chains outside the empty family
in the same unit frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical (Spacing)
open Critical.Interaction (Kernel)
open Mobius.Table (Kit Sound run)

namespace Frame

variable {κ : Type*} (F : Frame κ)

/-- A ladder between two of the specified template words. -/
def bridge (i j : Fin F.ends.count) (n : ℕ) : Family :=
  F.ladder (F.ends.outer i) (F.ends.inner j) n

/-- The vacuum is read by a chain ending in an outer template. -/
def vacantChain (i : Fin F.ends.count) (n : ℕ) : Family := F.crown i ((vacant,unit),n)

theorem summit_ratio (n : ℕ) : (F.summit F.ratio n).val = F.ratio.val^(n+1) :=
  (pow_succ' F.ratio.val n).symm

theorem summit_unit (n : ℕ) : (F.summit unit.2 n).val = F.ratio.val^n :=
  one_mul _

theorem bridge_zero (i j : Fin F.ends.count) :
    F.bridge i j 0 = join (F.topWord i unit.2) (F.lowWord j) := rfl

theorem bridge_succ (i j : Fin F.ends.count) (n : ℕ) :
    F.bridge i j (n+1) = join (join (ring (0,F.ratio) n)
      (F.topWord i (F.summit F.ratio n))) (F.lowWord j) := by
  have h₁ : resize F.ratio unit = (0,F.ratio) := Prod.ext rfl (Subtype.ext (mul_one _))
  have h₂ : resize (dial F.ratio (n+1:ℤ)) unit = (0,F.summit F.ratio n) := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change F.ratio.val^((n:ℤ)+1)*1 = _
    rw [mul_one,zpow_add₀ F.ratio.property.ne',zpow_natCast,zpow_one,← pow_succ,F.summit_ratio]
  rw [bridge,ladder,reachOut,h₁,h₂]
  rfl

theorem vacantChain_eq (i : Fin F.ends.count) (n : ℕ) :
    F.vacantChain i n = join (ring unit n) (F.topWord i (F.summit unit.2 n)) := by
  have hp := F.ratio.property.ne'
  have h₁ : resize F.ratio (F.sink 1 unit) = unit := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change F.ratio.val * (F.ratio.val^(-((1:ℕ):ℤ)) * 1) = 1
    rw [mul_one,Nat.cast_one,zpow_neg_one,mul_inv_cancel₀ hp]
  have h₂ : resize (dial F.ratio (n+1:ℤ)) (F.sink 1 unit) = (0,F.summit unit.2 n) := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change F.ratio.val^((n:ℤ)+1) * (F.ratio.val^(-((1:ℕ):ℤ)) * 1) = _
    rw [mul_one,Nat.cast_one,zpow_neg_one,zpow_add₀ hp,zpow_natCast,zpow_one,
      mul_assoc,mul_inv_cancel₀ hp,mul_one,F.summit_unit]
  rw [vacantChain,crown,reachOut,h₁,h₂]
  rfl

theorem count_bridge (i j : Fin F.ends.count) (n : ℕ) :
    count (F.bridge i j (n+1)).2 = n := by
  rw [F.bridge_succ,count_join,count_join,count_ring,topWord,lowWord,Pattern.count_at,Pattern.count_at,
    add_zero,add_zero]

theorem size_bridge (i j : Fin F.ends.count) (n : ℕ) :
    (F.bridge i j (n+1)).1 ≤ 1 + (F.ends.outer i).size + (F.ends.inner j).size := by
  rw [F.bridge_succ]
  exact Nat.add_le_add_right (Nat.add_le_add_right (card_ring (0,F.ratio) n) _) _

theorem count_vacantChain (i : Fin F.ends.count) (n : ℕ) :
    count (F.vacantChain i n).2 = n := by
  rw [F.vacantChain_eq,count_join,count_ring,topWord,Pattern.count_at,add_zero]

theorem size_vacantChain (i : Fin F.ends.count) (n : ℕ) :
    (F.vacantChain i n).1 ≤ 1 + (F.ends.outer i).size := by
  rw [F.vacantChain_eq]
  exact Nat.add_le_add_right (card_ring unit n) _

end Frame

namespace Fit

variable {κ : Type} {F : Frame κ} {ε Δ : ℝ} {K : Kernel 2} {k : Kit κ} (h : Fit F)
include h

theorem span_bridge (hε : ε ≤ 1) (hε₁ : ε*4 ≤ F.ends.unit.val) (hε₂ : ε*F.ratio.val ≤ F.ends.unit.val)
    (i j : Fin F.ends.count) (n : ℕ) :
    Span F.ratio.val ε F.ratio.val (4*(F.ratio.val * F.ratio.val^n)) (F.bridge i j (n+1)) := by
  rw [F.bridge_succ]
  exact ((Span.ring F.ratio_ge hε F.ratio n).join (h.span_top hε₁ i (F.summit F.ratio n))).join
    (h.span_low hε₂ j n)

theorem span_vacantChain (hε : ε ≤ 1) (hε₁ : ε*4 ≤ F.ends.unit.val)
    (i : Fin F.ends.count) (n : ℕ) :
    Span F.ratio.val ε 1 (4*(1 * F.ratio.val^n)) (F.vacantChain i n) := by
  rw [F.vacantChain_eq]
  exact (Span.ring F.ratio_ge hε Frame.unit.2 n).join (h.span_top hε₁ i (F.summit Frame.unit.2 n))

variable [Fintype κ] (hs : Sound K Δ k F.protect F.ratio.val)
include hs

theorem bridge_zero (i j : Fin F.ends.count) :
    reference K Δ k F.protect F.ratio.val (F.bridge i j 0) =
      Mobius.Table.value K ((F.ends.outer i).product Δ F.ends.unit * (F.ends.inner j).product Δ F.ends.unit) := by
  have hp := h.pair i j
  have hb := (F.topWord_plain i Frame.unit.2).join (F.lowWord_plain j)
  rw [F.bridge_zero,reference_eq hp,hb.plot hs hp,allLegs_join]
  exact congrArg (Mobius.Table.value K) (congrArg₂ (· * ·)
    (Pattern.allLegs_unit _ _ _) (Pattern.allLegs_unit _ _ _))

theorem bridge_succ (i j : Fin F.ends.count) (n : ℕ) :
    reference K Δ k F.protect F.ratio.val (F.bridge i j (n+1)) = Mobius.Table.value K
      (Mobius.Table.stretch Δ (F.ratio.val^(n+1)) ((F.ends.outer i).product Δ F.ends.unit) *
        run K Δ k F.ratio.val 0 F.ratio.val n ((F.ends.inner j).product Δ F.ends.unit)) := by
  rw [F.bridge_succ,(h.ladder_scene i j n).read_front hs,segment,
    Frame.topWord,Frame.lowWord,Pattern.allLegs_at,F.summit_ratio,Pattern.allLegs_unit]

theorem vacantChain (i : Fin F.ends.count) (n : ℕ) :
    reference K Δ k F.protect F.ratio.val (F.vacantChain i n) = Mobius.Table.value K
      (Mobius.Table.stretch Δ (F.ratio.val^n) ((F.ends.outer i).product Δ F.ends.unit) *
        run K Δ k F.ratio.val 0 1 n 1) := by
  rw [F.vacantChain_eq,(h.crown_scene i n).read_vacant hs,segment,Frame.topWord,Pattern.allLegs_at,
    F.summit_unit,allLegs_vacant]
  rfl

end Fit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
