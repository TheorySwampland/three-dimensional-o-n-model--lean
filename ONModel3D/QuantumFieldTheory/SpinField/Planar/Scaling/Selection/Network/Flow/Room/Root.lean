module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Root
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Removing a magnetic leg produces a cleared sphere at its own unit. The auxiliary point in the weight has exactly the same cost as the removed leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology

open Finset

variable {a : Fin w.1} {x : Item}

def socket (x : Item) : Sphere := (x.center,x.scaleOf)

theorem free_spared (h : Ratio A B) {u : Item} (hx : x.marks = 0) (hu : Free A B x u) :
    Spared A B (socket x) u := by
  have hl : x.last B = x.first := by
    cases x with
    | inl _ => rfl
    | inr x => exact False.elim (Nat.succ_ne_zero _ hx)
  have hh : x.hole A = 0 := by
    cases x with
    | inl _ => rfl
    | inr x => exact False.elim (Nat.succ_ne_zero _ hx)
  have hv := le_mul_of_one_le_left x.first_pos.le h.one
  rcases hu with hu|hu|hu
  · left
    rw [Apart,hl,radius_flip] at hu
    exact (add_le_add hv le_rfl).trans_lt hu
  · right
    rw [Within,hl,radius_flip] at hu
    exact (add_le_add le_rfl hv).trans_lt hu
  rw [Within,hh] at hu
  exact False.elim (hu.not_ge (add_nonneg (radial_pos _ _)
    (mul_nonneg h.pos.le (u.last_pos h.large.le).le)))

theorem Proper.root (hw : Proper F w) (hf : Fit F) (ha : (w.2 a).marks = 0) :
    ClearAt F (sift Differs (w.2 a) w) (socket (w.2 a)) := by
  let e := back Differs (w.2 a) w
  refine ⟨hw.legal.comp e.injective,fun i => hw.tuned (e i),power_first hw.tuned a,fun i =>
    free_spared (of_fit hf) ha (hw.legal (show a ≠ e i from ?_))⟩
  intro he
  have hd : (w.2 a,w.2 (e i)) ∈ Differs := back_mem _ _ _ _
  rw [← he] at hd
  exact hd.elim (fun h => h rfl) (fun h => h rfl)

theorem root_loss (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2) (ha : (w.2 a).marks = 0) :
    Bill.Loss 0 0 0 (bill F.ratio.val (Frame.rooted (root w (w.2 a)))) (bill F.ratio.val w) := by
  let v := sift Differs (w.2 a) w
  let q := socket (w.2 a)
  have hd (i : Fin w.1) : (w.2 a,w.2 i) ∈ Differs ↔ i ≠ a := by
    constructor
    · rintro hu rfl
      exact hu.elim (fun h => h rfl) (fun h => h rfl)
    exact fun hi => Grade.differs hf.one (of_fit hf).large (hw hi.symm)
  have hs : selected Differs (w.2 a) w = univ.erase a := by
    ext i
    simp only [selected,mem_filter,mem_univ,true_and,mem_erase,and_true,hd]
  have hv : (pad v q).1 = w.1 := by
    rw [pad_size]
    change (selected Differs (w.2 a) w).card + 1 = _
    rw [hs,card_erase_add_one (mem_univ a),card_univ,Fintype.card_fin]
  have hc : count (pad v q).2 = count w.2 := by
    rw [count_pad]
    unfold v count
    rw [sum_sift]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i = a
    · subst i; simp [ha]
    exact ite_eq_left ((hd i).mpr hi)
  have hb : Below F.ratio.val (pad v q) w := by
    refine Below.join (fun i => ⟨back Differs (w.2 a) w i,Before.refl _ _⟩) (fun _ =>
      ⟨a,rfl,le_rfl,?_⟩)
    exact (w.2 a).first_le F.ratio_ge
  have hl := hb.loss (k := 0) hv.le hv.ge hc.le hc.ge
  rw [Nat.cast_zero] at hl
  exact hl

theorem Ample.root_charge (h : Ample F N K) (hf : Fit F)
    (hw : Legal F.protect F.ratio.val w.2) (ha : (w.2 a).marks = 0) :
    Charge F K 1 (Frame.rooted (root w (w.2 a))) w := by
  have hl := root_loss hf hw ha
  have hk : Bill.limit F.ratio.val F.cost 1 0 0 ≤ K := by
    simpa [Bill.limit,Bill.multiplier] using h.bounds.one
  exact charge ((hl.fixed F.ratio_ge F.cost_pos (show |(1:ℝ)| ≤ 1 by norm_num)).mono
    F.ratio.property F.cost_pos hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
