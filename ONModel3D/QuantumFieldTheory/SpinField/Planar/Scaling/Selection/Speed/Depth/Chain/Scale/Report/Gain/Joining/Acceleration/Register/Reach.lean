module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Local growth of a finite connected set. The estimate needs
only the crossing property and does not count lattice paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Count

open Finset
open scoped Classical

variable {X U V : Finset Site} {x y : Site} {H K : ℝ} {k : ℕ}

theorem Connected.enlarge (h : Connected H X) (hK : H ≤ K) : Connected K X := by
  refine ⟨h.1,fun U V hU hV he => ?_⟩
  obtain ⟨i,hi,j,hj,hij⟩ := h.2 U V hU hV he
  exact ⟨i,hi,j,hj,hij.trans hK⟩

theorem Connected.cross (h : Connected H X)
    (hu : (X ∩ U).Nonempty) (hv : (X ∩ V).Nonempty) (he : X ⊆ U ∪ V) :
    ∃ i ∈ X ∩ U, ∃ j ∈ X ∩ V, ‖i-j‖ ≤ H := by
  apply h.2 _ _ hu hv
  ext i
  rw [mem_union,mem_inter,mem_inter]
  exact ⟨fun hi => (mem_union.mp (he hi)).imp (And.intro hi) (And.intro hi),
    fun hh => hh.elim And.left And.left⟩

def patch (H : ℝ) (X : Finset Site) (x : Site) (k : ℕ) :=
  X.filter (fun y => ‖x-y‖ ≤ k*H)

theorem mem_patch : y ∈ patch H X x k ↔ y ∈ X ∧ ‖x-y‖ ≤ k*H := mem_filter

theorem patch_subset (H : ℝ) (X : Finset Site) (x : Site) (k : ℕ) :
    patch H X x k ⊆ X := filter_subset _ _

theorem Connected.patch_card (h : Connected H X) (hH : 0 ≤ H) (hx : x ∈ X) (k : ℕ) :
    min k X.card ≤ (patch H X x k).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : (patch H X x k).card < X.card
    · have h₀ : x ∈ patch H X x k := mem_patch.mpr ⟨hx,by rw [sub_self,norm_zero]; positivity⟩
      obtain ⟨i,hi,j,hj,he⟩ := h.2 _ _ ⟨x,h₀⟩ (sdiff_nonempty_of_card_lt_card hk)
        (union_sdiff_of_subset (patch_subset H X x k)).symm
      have hh : insert j (patch H X x k) ⊆ patch H X x (k+1) := by
        intro a ha
        rw [mem_patch,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        rcases mem_insert.mp ha with hja|ha
        · subst a
          exact ⟨(mem_sdiff.mp hj).1,(norm_sub_le_norm_sub_add_norm_sub x i j).trans
            (add_le_add (mem_patch.mp hi).2 he)⟩
        exact ⟨(mem_patch.mp ha).1,(mem_patch.mp ha).2.trans (le_add_of_nonneg_right hH)⟩
      have hb := card_le_card hh
      rw [card_insert_of_notMem (mem_sdiff.mp hj).2] at hb
      omega
    have hh : patch H X x k ⊆ patch H X x (k+1) := by
      intro a ha
      rw [mem_patch,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact ⟨(mem_patch.mp ha).1,(mem_patch.mp ha).2.trans (le_add_of_nonneg_right hH)⟩
    exact (min_le_right _ _).trans ((le_of_not_gt hk).trans (card_le_card hh))

theorem Connected.diam (h : Connected H X) (hH : 0 ≤ H) (hx : x ∈ X) (hy : y ∈ X) :
    ‖x-y‖ ≤ X.card*H := by
  have hc := h.patch_card hH hx X.card
  rw [min_self] at hc
  have he := eq_of_subset_of_card_le (patch_subset _ _ _ _) hc
  exact (mem_patch.mp (show y ∈ patch H X x X.card by rw [he]; exact hy)).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Count
end
