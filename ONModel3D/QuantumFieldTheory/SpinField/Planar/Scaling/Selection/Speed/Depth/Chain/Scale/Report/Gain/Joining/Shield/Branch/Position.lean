module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Branch.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Branch.Length

/-! Witness every prior registration by a position from an earlier
layer. A hit on a stopping cell itself can be assigned to an added
position. The antichain property prevents using it twice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

variable {X M : Type} {R : Register X} {F : Forest M}

structure Position (R : Register X) (F : Forest M) where
  cell : ℕ → M → X
  inherit_cell : ∀ j m, cell (j+1) m = R.parent j (cell j m)
  stopped : ∀ j i, i ∈ R.stops j → ∃ m, F.birth m = j ∧ cell j m = i
  new_cell : ∀ j i, i ∈ R.added j → ∃ m ∈ F.present j, cell (j+1) m = i
  root : ∀ m, m ∉ F.event → cell (F.birth m) m ∈ R.stops (F.birth m)
  antichain : ∀ m i j, cell i m ∈ R.stops i → cell j m ∈ R.stops j → i = j

namespace Position

variable (h : Position R F)

theorem old (j : ℕ) : ∀ i ∈ R.old j, ∃ m, F.birth m < j ∧ h.cell j m = i := by
  induction j with
  | zero => simp [R.empty]
  | succ j ih =>
    rw [R.step]
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      rcases mem_union.mp hx with hx|hx
      · obtain ⟨m,hm,he⟩ := ih x hx
        exact ⟨m,by omega,by rw [h.inherit_cell,he]⟩
      obtain ⟨m,hm,he⟩ := h.stopped j x hx
      exact ⟨m,by omega,by rw [h.inherit_cell,he]⟩
    obtain ⟨m,hm,he⟩ := h.new_cell j i hi
    exact ⟨m,Nat.lt_succ_of_le (mem_filter.mp hm).2.le,he⟩

private theorem charge {j n : ℕ} (hj : j < n) :
    (R.old j ∩ R.stops j).card ≤
      ((F.past n).filter fun m => h.cell j m ∈ R.stops j).card := by
  refine (card_le_card ?_).trans (card_image_le (f := h.cell j))
  intro i hi
  obtain ⟨h₀,h₁⟩ := mem_inter.mp hi
  obtain ⟨m,hm,rfl⟩ := h.old _ _ h₀
  have he : m ∈ F.event := by
    by_contra hn
    exact hm.ne (h.antichain m _ _ (h.root m hn) h₁)
  exact mem_image.mpr ⟨m,mem_filter.mpr ⟨mem_filter.mpr ⟨he,hm.trans hj⟩,h₁⟩,rfl⟩

include h in
theorem boundary (n : ℕ) :
    ∑ j ∈ range n, (R.old j ∩ R.stops j).card ≤ (F.past n).card := by
  refine (sum_le_sum (fun j hj => h.charge (mem_range.mp hj))).trans ?_
  simp only [card_filter]
  rw [sum_comm]
  have hs (m : M) : ((range n).filter fun j => h.cell j m ∈ R.stops j).card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj => ?_
    exact h.antichain m i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hh := sum_le_sum (s := F.past n) (fun m _ => hs m)
  rw [sum_const,smul_eq_mul,mul_one] at hh
  simpa only [card_filter] using hh

end Position

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
