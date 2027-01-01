module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial.Rotation

/-! Move the actual active subset and its enumeration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial

open Network Network.Flow Finset
open Recovery.Letter.Restart.Symmetry (Space Group3 digit)
open Letter.Period.Magnetic
open Report (Mode Fourier Active zone)
open Packing (Grid)
open scoped Classical

variable {A : Type} {m : ℕ} {r : ℝ} (g : Space)

def move (s : Active m r) : Active m r :=
  ⟨s.val.image (digit g m),mem_powerset.mpr (by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (Cube.zone_digit (motion g) m r j).mp (mem_powerset.mp s.property hj))⟩

theorem move_iff (s : Active m r) (i : Grid m) :
    digit g m i ∈ (move g s).val ↔ i ∈ s.val :=
  by
  constructor
  · intro hi
    obtain ⟨j,hj,hij⟩ := mem_image.mp hi
    exact (digit g m).injective hij ▸ hj
  exact fun hi => mem_image_of_mem _ hi

def active (m : ℕ) (r : ℝ) : Equiv.Perm (Active m r) where
  toFun := move g
  invFun := move g⁻¹
  left_inv s := by
    apply Subtype.ext
    ext i
    have he : digit g⁻¹ m (digit g m i) = i := by
      apply Subtype.ext
      change Recovery.Letter.Restart.Symmetry.site g⁻¹
        (Recovery.Letter.Restart.Symmetry.site g i.val) = i.val
      rw [map_inv]
      exact Equiv.symm_apply_apply _ _
    have h := move_iff g⁻¹ (move g s) (digit g m i)
    rw [he] at h
    exact h.trans (move_iff g s i)
  right_inv s := by
    apply Subtype.ext
    ext i
    have he : digit g m (digit g⁻¹ m i) = i := by
      apply Subtype.ext
      change Recovery.Letter.Restart.Symmetry.site g
        (Recovery.Letter.Restart.Symmetry.site g⁻¹ i.val) = i.val
      rw [map_inv]
      exact Equiv.apply_symm_apply _ _
    have h := move_iff g (move g⁻¹ s) (digit g⁻¹ m i)
    rw [he] at h
    exact h.trans (move_iff g⁻¹ s i)

variable (s : Active m r)

def index : Fin s.val.card ≃ Fin (move g s).val.card :=
  s.val.equivFin.symm.trans (((digit g m).subtypeEquiv (fun i => (move_iff g s i).symm)).trans
    (move g s).val.equivFin)

theorem placed (i : Fin s.val.card) :
    Report.site (move g s).val (index g s i) = digit g m (Report.site s.val i) := by
  simp only [Report.site,index,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

variable (β : Group3 →* Equiv.Perm A)

def modes : (Fin s.val.card → Mode A) ≃ (Fin (move g s).val.card → Mode A) :=
  Equiv.arrowCongr (index g s) (mode β g)

theorem modes_apply (j : Fin s.val.card → Mode A) (i : Fin s.val.card) :
    modes g s β j (index g s i) = mode β g (j i) := by
  change mode β g (j ((index g s).symm (index g s i))) = _
  rw [Equiv.symm_apply_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial
end
