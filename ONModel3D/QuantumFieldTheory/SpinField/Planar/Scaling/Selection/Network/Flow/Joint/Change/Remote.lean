module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Scene
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Pairing

/-! The outer list of the long period is a legal test in the
short-period chart, including all intervening marked levels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Mark
open Slot (Room Placement Local)
open scoped Classical

variable {κ κ' J : Type} [CommRing J] [Algebra ℝ J] {F : Frame κ} {H : Frame κ'}
    {q q' : ℝ} {L : Mark.Space J →ₗ[J] J}

theorem remote (h : Fit H) (p : Placement H q')
    (hA : F.protect = H.protect) {d : ℕ} (hd : H.period = F.period^d)
    (i : Fin H.ends.count) : Book.Remote F (H.topWord i Frame.unit.2) := by
  refine ⟨?_,tuned_top p hd i,fun j => Or.inl ?_⟩
  · rw [hA]
    exact (h.outer i).legal _
  rw [hA]
  have hh := h.upper i Frame.unit.2 j
  rw [sub_zero] at hh
  exact hh

theorem mixed_entry (L : Mark.Space J →ₗ[J] J) (A : Module.End J (Mark.Space J))
    (i : κ') (j : κ) :
    row H L i (A (column F J j)) =
      ∑ k : Fin H.ends.count × Fin F.ends.count,
        algebraMap ℝ J (H.ends.left i k.1 * F.ends.right j k.2) *
          view L (H.topWord k.1 Frame.unit.2) (A (word J (F.lowWord k.2))) := by
  rw [row_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  change _ * ((view L (H.topWord u Frame.unit.2)).comp A) (column F J j) = _
  rw [column_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_mul,mul_assoc]
  rfl

variable [Fintype κ] {D : Module.End J (κ → J)} {hd : ∀ y, gram F L (D y) = y}
    {R : Family → J} {U : Local F q → Mark.Space J} {p : Placement F q}

theorem mixed_level (h : ∀ i, Linked L p (panel F L D hd) R U
      (H.topWord i Frame.unit.2) (view L (H.topWord i Frame.unit.2))) (i : κ') (j : κ) (n : ℕ) :
    row H L i ((panel F L D hd).level n (column F J j)) =
      ∑ k : Fin H.ends.count × Fin F.ends.count,
        algebraMap ℝ J (H.ends.left i k.1 * F.ends.right j k.2) *
          R (join (H.topWord k.1 Frame.unit.2) (enter F n (F.lowWord k.2))) := by
  rw [mixed_entry]
  refine Finset.sum_congr rfl fun k _ => congrArg (_ * ·) ?_
  have hv := (h k.1).observation ⟨_,p.localWord k.2⟩ n
  rw [(h k.1).low] at hv
  exact hv.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
