module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger.Extra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree.Through
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Account for all occupied ancestors along a binary
witness. The cost of descending two edges is absorbed by charging
a fixed amount at each leaf. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger

open Finset
open Shield.Tree (Balls Grid shrink family forest InBox Child Far Density Short Spaced Along)
open Sweep (Witness State)
open scoped Classical

variable {T E U : Type} [MetricSpace E] [DecidableEq U] {B : Balls T E}
    {G : Grid E} {w : Witness T} {z y : E} {r D M : ℝ} {m n : ℕ}

structure Stamp (E U : Type) [MetricSpace E] [DecidableEq U] where
  stem : E → ℝ → Finset U
  fee : ℕ
  ratio : ℝ
  large : 256 ≤ ratio
  horizon : ℝ
  shallow : ∀ z r, 0 < r → horizon ≤ ratio*r → (stem z r).card ≤ fee
  descend : ∀ z y r t, 0 < t → 3*t ≤ 2*r → r ≤ ratio*t → dist z y ≤ 15*r →
    extra (stem y t) (stem z r) ≤ fee

namespace Stamp

variable (H : Stamp E U)

def localCost (D : ℝ) := H.fee*(⌈D⌉₊+2)

def packet (B : Balls T E) (i : T) := H.stem (B.center i) (B.radius i)

def book (B : Balls T E) (I : Finset T) := I.biUnion (H.packet B)

theorem branch (hr : 0 < r) (hy : Child G z r y) :
    extra (H.stem y (r/256)) (H.stem z r) ≤ H.fee := by
  apply H.descend _ _ _ _ (by positivity)
  · linarith only [hr]
  · linarith only [mul_le_mul_of_nonneg_right H.large hr.le]
  linarith only [hy.2,hr]

variable [Fintype T]

theorem leaf (hr : 0 < r) (hR : (256:ℝ)^(2*m+1) ≤ H.ratio) :
    extra (H.book B (Tree.eligible B z r (2*m))) (H.stem z r) ≤
      (Tree.eligible B z r (2*m)).card * H.fee := by
  refine (extra_list _ _ _).trans ?_
  rw [← Nat.nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ H.fee fun i hi => ?_
  obtain ⟨ha,hb,hc⟩ := Tree.mem_eligible.mp hi
  refine H.descend _ _ _ _ (B.positive i) (by linarith only [hr,hc]) ?_
    (by linarith only [ha,hr])
  have hlt := (div_lt_iff₀ (by positivity : 0 < (256:ℝ)^(2*m+1))).mp hb
  rw [mul_comm]
  exact hlt.le.trans (mul_le_mul_of_nonneg_left hR (B.positive _).le)

theorem tree (hd : Density B m M D) (hR : (256:ℝ)^(2*m+1) ≤ H.ratio)
    (hw : w ∈ family G B m n z r) (hr : 0 < r) :
    extra (H.book B w.high) (H.stem z r) + 2*H.fee ≤ H.localCost D * w.tips := by
  induction n generalizing w z r with
  | zero => simp [family] at hw
  | succ n ih =>
    rcases Tree.mem_family.mp hw with (⟨i,_,rfl⟩|rfl)|⟨x,y,⟨hx,hy,hf⟩,u,hu,v,hv,rfl⟩
    · simp only [Tree.point,book,biUnion_empty,extra,empty_sdiff,card_empty,
        Witness.tips,card_singleton,add_zero,mul_one,zero_add,localCost]
      rw [Nat.mul_add,Nat.mul_comm H.fee 2]
      omega
    · have he := H.leaf (B := B) (z := z) hr hR
      have hc : (Tree.eligible B z r (2*m)).card ≤ ⌈D⌉₊ :=
        Nat.cast_le.mp ((hd.large z r hr).trans (Nat.le_ceil D))
      simp only [Tree.group,Witness.tips,card_empty,zero_add,mul_one,localCost]
      rw [Nat.mul_add,Nat.mul_comm H.fee 2,Nat.mul_comm H.fee ⌈D⌉₊]
      exact Nat.add_le_add_right (he.trans (Nat.mul_le_mul_right _ hc)) _
    obtain ⟨hl,_⟩ := Tree.separate hr hf hu hv
    rw [Tree.merge_tips hl,Nat.mul_add]
    have ht := ih hu (div_pos hr (by norm_num))
    have hs := ih hv (div_pos hr (by norm_num))
    have he (a : Witness T) (c : E) (hc : Child G z r c) :=
      (extra_triangle (H.book B a.high) (H.stem c (r/256)) (H.stem z r)).trans
        (Nat.add_le_add_left (H.branch hr hc) _)
    have hu' : H.book B (Tree.merge u v).high = H.book B u.high ∪ H.book B v.high :=
      union_biUnion
    rw [hu']
    have hv' := (extra_union _ _ (H.stem z r)).trans (Nat.add_le_add (he u x hx) (he v y hy))
    omega

end Stamp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger
end
