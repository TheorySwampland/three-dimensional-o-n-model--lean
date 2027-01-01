module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Sites

/-! Read and write labels using the exact record of the occupied
site and the independent ordinary children. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Finset Network Network.Flow Acceleration
open Letter.Period.Magnetic.Packing (Grid)
open Register (Packet)
open Cluster (child)
open Precision.Raise (Record word word_idle word_else word_occupied site_child)
open scoped Classical

variable {m : ℕ} {H : ℝ} {A : Type} (z : Site) (S : Finset (Grid m)) (i : Grid m)
    (hi : i ∈ S) (h : Packet H (child z i)) (a : A)

def record (hi : i ∈ S) (w : ↥S → A) : Record A h (free z S i) :=
  (fun _ _ => w ⟨i,hi⟩, w ∘ digit z S i)

theorem occupied_word (x : Record A h (free z S i)) (j : Fin (child z i).card)
    (b : ↥(Cluster.site h j)) : word h a x z i = x.1 j b := by
  have hb : address z i ∈ Cluster.site h j := by rw [site_child]; exact mem_singleton_self _
  rw [word_occupied h a x (disjoint z S i) z i j hb]
  exact congrArg (x.1 j) (Subtype.ext (mem_singleton.mp
    (show b.val ∈ {address z i} from (site_child z i h j) ▸ b.property)).symm)

theorem ordinary_word (x : Record A h (free z S i)) (j : Grid m) (hj : j ≠ i) (hs : j ∈ S) :
    word h a x z j = x.2 (number z S i j hj hs) :=
  word_idle h a x z j ((mem_free z S i j).mpr ⟨hj,hs⟩)

include hi in
theorem read_word (w : ↥S → A) : word h a (record z S i h hi w) z = Gap.Array.pad S a w := by
  funext j
  by_cases hs : j ∈ S
  · rw [Gap.Array.pad,dite_eq_left hs]
    by_cases hj : j = i
    · subst j
      let k : Fin (child z i).card := ⟨0,by simp [child]⟩
      have hb : address z i ∈ Cluster.site h k := by rw [site_child]; exact mem_singleton_self _
      exact word_occupied h a _ (disjoint z S i) z i k hb
    rw [ordinary_word z S i h a _ j hj hs]
    exact congrArg w (digit_number z S i j hj hs)
  have hj : j ≠ i := fun h => hs (h.symm ▸ hi)
  have hm : address z j ∉ Register.support (child z i) := by
    rw [occupied,mem_singleton]
    exact (injective z).ne hj
  have hb : address z j ∉ free z S i := fun h => hs ((mem_free z S i j).mp h).2
  rw [Gap.Array.pad,dite_eq_right hs]
  exact word_else h a _ z j hm hb

def records (hi : i ∈ S) : (↥S → A) ≃ Record A h (free z S i) where
  toFun := record z S i h hi
  invFun := fun x => Gap.Array.trim S (word h a x z)
  left_inv w := by dsimp only; rw [read_word z S i hi h a,Gap.Array.trim_pad]
  right_inv x := by
    refine Prod.ext (funext fun j => funext fun b => occupied_word z S i h a x j b)
      (funext fun k => ?_)
    let j := digit z S i k
    change word h a x z j.val = _
    rw [ordinary_word z S i h a _ _ (digit_ne _ _ _ _) j.property,number_digit]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
