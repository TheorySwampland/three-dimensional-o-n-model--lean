module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger.Segment

/-! Charge a path through all scales up to its
diameter. Repeating the last center lets the common horizon
depend on the leaf count even when the path is short. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger

open Finset
open Shield.Tree (Balls Grid shrink family forest InBox Child Far Density Short Spaced Along)
open Sweep (Witness State)
open scoped Classical

variable {T E U : Type} [MetricSpace E] [DecidableEq U] {B : Balls T E}
    {G : Grid E} {w : Witness T} {z y : E} {r D M : ℝ} {m n : ℕ}

namespace Stamp

variable (H : Stamp E U) {L : List E} {A : Finset U}

def heads (L : List E) (r : ℝ) := L.toFinset.biUnion fun z => H.stem z r

theorem heads_cons (z : E) (L : List E) (r : ℝ) :
    H.heads (z::L) r = H.stem z r ∪ H.heads L r := by
  rw [heads,heads,List.toFinset_cons,biUnion_insert]

theorem fixed (h : ∀ z ∈ L, extra (H.stem z r) A ≤ H.fee) :
    extra (H.heads L r) A ≤ H.fee*L.length := by
  induction L with
  | nil => simp [extra,heads]
  | cons z l ih =>
    rw [H.heads_cons,List.length_cons,Nat.mul_succ,Nat.add_comm (H.fee * _)]
    exact (extra_union _ _ _).trans (Nat.add_le_add (h z List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem path (hr : 0 < r) (hs : Short r L) (hk : L.length ≤ n)
    (h : ∀ z ∈ L, extra (H.stem z (n*r)) A ≤ H.fee) :
    extra (H.heads L r) A ≤ 2*H.fee*n := by
  by_cases hl : L.length = 0
  · rw [List.length_eq_zero_iff.mp hl]
    simp [heads,extra]
  have hp : 0 < L.length := Nat.pos_of_ne_zero hl
  let f : ℕ → E := fun i => L[min i (L.length - 1)]'(by omega)
  have he (i : ℕ) (hi : i < L.length) : f i = L[i] := by
    simp only [f,min_eq_left (show i ≤ L.length-1 by omega)]
  have hc : ∀ i : ℕ, i+1 < n → dist (f i) (f (i+1)) ≤ 15*r := by
    intro i _
    by_cases hi : i+1 < L.length
    · rw [he _ (by omega),he _ hi]
      exact List.isChain_iff_getElem.mp hs i hi
    have hz : f i = f (i+1) := by
      simp only [f,min_eq_right (show L.length-1 ≤ i by omega),
        min_eq_right (show L.length-1 ≤ i+1 by omega)]
    rw [hz,dist_self]
    exact mul_nonneg (by norm_num) hr.le
  have hu : H.heads L r ⊆ H.segment f r n := by
    intro u hu
    obtain ⟨z,hz,hi⟩ := mem_biUnion.mp hu
    obtain ⟨i,h',rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz)
    refine mem_biUnion.mpr ⟨i,mem_range.mpr (h'.trans_le hk),?_⟩
    rwa [he i h']
  have hb := H.segment_bound hr f (hp.trans_le hk) hc
  have hd := h (f 0) (by rw [he _ hp]; exact List.getElem_mem _)
  refine (extra_mono hu (Finset.Subset.refl _)).trans ?_
  exact (extra_triangle _ _ A).trans ((Nat.add_le_add_left hd _).trans (by omega))

end Stamp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger
end
