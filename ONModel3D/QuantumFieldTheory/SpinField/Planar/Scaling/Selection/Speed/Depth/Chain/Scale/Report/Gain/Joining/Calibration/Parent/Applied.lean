module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free.Charge

/-! Rewrite the paid linear part in terms of the same children
and private records as the general packet expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Network Network.Flow Acceleration Finset
open Slot (Mass Room)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid)
open Cluster (Scheme child child_output)
open Precision.Raise (word Record child_cover child_free)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ : ℝ}
    {m n : ℕ} (g : Scheme F u r H δ m n) (l : Length F u r δ)
    (η : Wide) (z : Site) (S : Finset (Grid m)) (i : Grid m)
    (d : Entries A F (r*(1/2+δ)) r) (U : A → Mass F u)
    (pad : A) (K : Word A m → Law A)

theorem children_eq :
    Precision.Raise.children S {z} (child z i) = free z S i := by
  rw [Precision.Raise.child_single]
  ext x
  by_cases h : ∃ j : Grid m, address z j = x
  · obtain ⟨j,rfl⟩ := h
    rw [mem_free,mem_erase]
    simp only [ne_eq,(injective z).eq_iff]
    exact and_congr_right fun _ => by
      rw [mem_image]
      exact ⟨fun ⟨k,hk,he⟩ => (injective z he) ▸ hk,fun h => ⟨_,h,rfl⟩⟩
  rw [mem_erase,free,mem_image,mem_image]
  exact ⟨fun hh => False.elim (h ⟨hh.2.choose,hh.2.choose_spec.2⟩),
    fun hh => False.elim (h ⟨hh.choose,hh.choose_spec.2⟩)⟩

def applied {B : Finset Site} (hd : Disjoint (Register.support (child z i)) B)
    (hb : Precision.Raise.Covered m {z} B) (a : A) :=
  ∑ x : Record A (packet g z i).1 B,
    (K (word (packet g z i).1 pad x z)).mass a •
      Precision.Raise.raw g η (packet g z i).1 l.edge hd l.small l.lattice
        (child_output z i).subset hb d U x

theorem old_applied (a : A) :
    old g l η z S i d U pad K a =
    applied g l η z i d U pad K (child_free S {z} (child z i)) (child_cover S _ _) a := by
  have aux (B) (he : B = free z S i) (hd : Disjoint (Register.support (child z i)) B)
      (hb : Precision.Raise.Covered m {z} B) :
      old g l η z S i d U pad K a = applied g l η z i d U pad K hd hb a := by
    subst B
    rfl
  exact aux _ (children_eq z S i) _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
