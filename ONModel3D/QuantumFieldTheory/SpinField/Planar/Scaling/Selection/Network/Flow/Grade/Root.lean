module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Distant

/-! Removing the magnetic point selected by a root never deletes an interval of a legal diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {A B : ℝ} {w v : Family} {x y : Item} {m : ℕ}

def Retains (w : Family) (x : Item) : Prop :=
  ∀ i, 0 < (w.2 i).height → (x,w.2 i) ∈ Differs

theorem height_of_bin (hB : 1 < B) {z : Bin} (h : z ∈ band B x) : 0 < x.height := by
  rw [← card_band hB]
  exact Finset.card_pos.mpr ⟨z,h⟩

theorem Retains.root (h : Retains w x) (hB : 1 < B) :
    amount B w ≤ amount B (Flow.root w x).1 := by
  refine Finset.card_le_card fun z hz => ?_
  obtain ⟨i,hi⟩ := mem_bins.mp hz
  obtain ⟨j,hj⟩ := sift_item (h i (height_of_bin hB hi))
  exact mem_bins.mpr ⟨j,by change z ∈ band B ((sift Differs x w).2 j); rwa [hj]⟩

theorem Retains.join (h : Retains w x) (hB : 1 < B) (v : Family) :
    amount B w ≤ amount B (Flow.root (Flow.join w v) x).1 := by
  refine Finset.card_le_card fun z hz => ?_
  obtain ⟨i,hi⟩ := mem_bins.mp hz
  let k := Fin.castAdd v.1 i
  have he : (Flow.join w v).2 k = w.2 i := by simp only [Flow.join,k,Fin.append_left]
  obtain ⟨j,hj⟩ := sift_item (w := Flow.join w v) (i := k) (S := Differs) (y := x)
    (by rw [he]; exact h i (height_of_bin hB hi))
  exact mem_bins.mpr ⟨j,by
    change z ∈ band B ((sift Differs x (Flow.join w v)).2 j)
    rwa [hj,he]⟩

theorem differs (hA : 1 ≤ A) (hB : 1 < B) (h : Free A B x y) : (x,y) ∈ Differs := by
  change y.center ≠ x.center ∨ y.first ≠ x.first
  by_contra! hn
  rcases h with h|h|h
  · have hz : radius (0 : Point 2) = 0 := by simp [radius]
    rw [Apart,hn.1,sub_self,hz] at h
    exact h.not_ge (add_nonneg (mul_nonneg (zero_le_one.trans hA) (x.last_pos hB.le).le)
      (mul_nonneg (zero_le_one.trans hA) (y.last_pos hB.le).le))
  · exact (last_lt_first hA hB h).not_ge (hn.2.trans_le (x.first_le hB.le))
  exact (last_lt_first hA hB h).not_ge (hn.2.symm.trans_le (y.first_le hB.le))

theorem root_point (hA : 1 ≤ A) (hB : 1 < B) (hw : Legal A B w.2) (hm : IsPoint w m) :
    Retains w (slot w (Nat.pair m 0)) := by
  let j : Fin w.1 := ⟨m,hm.1⟩
  have he : slot w (Nat.pair m 0) = w.2 j := by simp [slot,Nat.unpair_pair,hm.1,j]
  rw [he]
  intro i hi
  apply differs hA hB
  apply hw
  intro hji
  have hz : 0 < (slot w (Nat.pair m 0)).height := by rwa [he,hji]
  have hp := hm.2
  cases hu : slot w (Nat.pair m 0) with
  | inl l => rw [hu] at hz; exact Nat.lt_irrefl 0 hz
  | inr l => rw [hu] at hp; exact Nat.succ_ne_zero _ hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
