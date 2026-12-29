module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Whole.Definition
import Mathlib.Algebra.BigOperators.Fin

/-! Concatenate a cyclic sequence of positive-width intervals and retain its
explicit origin at each block boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint

variable {N : ℕ+}

def residueFin (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun x := ⟨x.val,ZMod.val_lt x⟩
  invFun i := i.val
  left_inv := ZMod.natCast_zmod_val
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

def offset (W : ZMod N.val → ℕ+) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (W (i : ZMod N.val)).val

def segment (W : ZMod N.val → ℕ+) :
    (Σ i : Fin N.val, Fin (W (i.val : ZMod N.val)).val) ≃ Σ i : ZMod N.val, ZMod (W i).val :=
  Equiv.sigmaCongr (residueFin N.val).symm (fun i => (residueFin (W (i.val : ZMod N.val)).val).symm)

def axisEquiv (W : ZMod N.val → ℕ+) :
    (Σ i : ZMod N.val, ZMod (W i).val) ≃ ZMod (length W).val :=
  (segment W).symm.trans (finSigmaFinEquiv.trans
      ((finCongr (show (∑ i : Fin N.val, (W (i.val : ZMod N.val)).val) = (length W).val from
        Equiv.sum_comp (residueFin N.val).symm fun i => (W i).val)).trans
        (residueFin (length W).val).symm))

theorem axis_apply (W : ZMod N.val → ℕ+) (x : Σ i : ZMod N.val, ZMod (W i).val) :
    axisEquiv W x = ((offset W x.1.val + x.2.val : ℕ) : ZMod (length W).val) := by
  obtain ⟨⟨i,t⟩,rfl⟩ := (segment W).surjective x
  unfold axisEquiv
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  change ((finSigmaFinEquiv (n := fun a : Fin N.val => (W (a.val : ZMod N.val)).val)
    ⟨i,t⟩).val : ZMod (length W).val) =
    ((offset W (i.val : ZMod N.val).val + (t.val : ZMod (W (i.val : ZMod N.val)).val).val : ℕ) :
      ZMod (length W).val)
  rw [finSigmaFinEquiv_apply, ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt t.isLt]
  simp only [offset, Fin.val_castLE]
  exact congrArg (fun n : ℕ => ((n+t.val : ℕ) : ZMod (length W).val))
    (Fin.sum_univ_eq_sum_range (fun j : ℕ => (W (j : ZMod N.val)).val) i.val)

theorem offset_next (W : ZMod N.val → ℕ+) (i : ZMod N.val) :
    (offset W (i+1).val : ZMod (length W).val) =
      (offset W i.val : ZMod (length W).val) + ((W i).val : ZMod (length W).val) := by
  have hi : i.val < N.val := ZMod.val_lt i
  have hn : i+1 = ((i.val+1 : ℕ) : ZMod N.val) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  have hs : offset W (i.val+1) = offset W i.val + (W i).val := by
    rw [offset, Finset.sum_range_succ, ZMod.natCast_zmod_val]
    rfl
  rw [← Nat.cast_add, ← hs, hn]
  by_cases h : i.val+1 < N.val
  · rw [ZMod.val_natCast_of_lt h]
  · have he : i.val+1 = N.val := by omega
    have hl : offset W N.val = (length W).val := by
      rw [offset, ← Fin.sum_univ_eq_sum_range (fun i : ℕ => (W (i : ZMod N.val)).val)]
      exact Equiv.sum_comp (residueFin N.val).symm fun i => (W i).val
    rw [he, ZMod.natCast_self, ZMod.val_zero, hl, ZMod.natCast_self]
    simp [offset]

theorem axis_coord (W : ZMod N.val → ℕ+) (i : ZMod N.val) (z : ℤ)
    (hz : 0 ≤ z ∧ z < (W i).val) :
    axisEquiv W ⟨i,(z : ZMod (W i).val)⟩ =
      (offset W i.val : ZMod (length W).val) + (z : ZMod (length W).val) := by
  have h : ((z : ZMod (W i).val).val : ℤ) = z :=
    (ZMod.val_intCast z).trans (Int.emod_eq_of_lt hz.1 hz.2)
  rw [axis_apply, Nat.cast_add]
  exact congrArg ((offset W i.val : ZMod (length W).val) + ·)
    ((Int.cast_natCast (z : ZMod (W i).val).val).symm.trans (congrArg Int.cast h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint
end
