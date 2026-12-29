module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Strip.Definition

/-! Identify the half-layer sites and index the two boundary lines on the
original second cyclic coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open Balance.Heat.Board
open Scaling.Equator.Loop.Time.Light.Slab

def stripSite (m L : ℕ+) : (strip m L).Site ≃ Fin m.val × ZMod L.val where
  toFun x := (⟨x.val.1.val,(strip_side m L x.val).mp x.property⟩,x.val.2)
  invFun y := ⟨((y.1.val : ZMod (2*m:ℕ+).val),y.2),by
    apply (strip_side m L _).mpr
    change (y.1.val : ZMod (2*m:ℕ+).val).val < m.val
    rw [ZMod.val_natCast_of_lt]
    · exact y.1.isLt
    · change y.1.val < 2*m.val
      have h := y.1.isLt
      omega⟩
  left_inv x := Subtype.ext (Prod.ext (ZMod.natCast_zmod_val _) rfl)
  right_inv y := by
    refine Prod.ext (Fin.ext ?_) rfl
    apply ZMod.val_natCast_of_lt
    change y.1.val < 2*m.val
    have h := y.1.isLt
    omega

def stripCutOne (m L : ℕ+) : (strip m L).Cut 1 ≃ Empty := by
  let : IsEmpty ((strip m L).Cut 1) := ⟨fun x => x.property rfl⟩
  exact Equiv.equivEmpty _

def portIndex (m : ℕ+) (b : Bool) : ℕ :=
  if b then m.val-1 else (2*m:ℕ+).val-1

theorem portIndex_lt (m : ℕ+) (b : Bool) : portIndex m b < (2*m:ℕ+).val := by
  have hm := m.pos
  cases b
  · change 2*m.val-1 < 2*m.val
    omega
  · change m.val-1 < 2*m.val
    omega

def stripPort (m L : ℕ+) (b : Bool) (y : ZMod L.val) : (strip m L).Cut 0 := by
  refine ⟨((portIndex m b : ZMod (2*m:ℕ+).val),y),(strip_cut_iff m L _).mpr ?_⟩
  change (portIndex m b : ZMod (2*m:ℕ+).val).val = m.val-1 ∨
    (portIndex m b : ZMod (2*m:ℕ+).val).val = (2*m:ℕ+).val-1
  rw [ZMod.val_natCast_of_lt (portIndex_lt m b)]
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem stripPort_val (m L : ℕ+) (b : Bool) (y : ZMod L.val) :
    (stripPort m L b y).val.1.val = portIndex m b :=
  ZMod.val_natCast_of_lt (portIndex_lt m b)

theorem stripPort_side (m L : ℕ+) (b : Bool) (y : ZMod L.val) :
    (strip m L).side (stripPort m L b y).val = !b := by
  have hm := m.pos
  cases b
  · apply Bool.eq_true_of_not_eq_false
    rw [strip_side,stripPort_val]
    change ¬ 2*m.val-1 < m.val
    omega
  · change (strip m L).side (stripPort m L true y).val = false
    rw [strip_side,stripPort_val]
    change m.val-1 < m.val
    omega

def stripCutZero (m L : ℕ+) : (strip m L).Cut 0 ≃ Bool × ZMod L.val where
  toFun x := (!(strip m L).side x.val,x.val.2)
  invFun u := stripPort m L u.1 u.2
  left_inv x := by
    have hm := m.pos
    have h := (strip_cut_iff m L x.val).mp x.property
    change x.val.1.val = m.val-1 ∨ x.val.1.val = 2*m.val-1 at h
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    apply ZMod.val_injective _
    change (stripPort m L (!(strip m L).side x.val) x.val.2).val.1.val = x.val.1.val
    rw [stripPort_val]
    rcases h with ha|ha
    · have hs : (strip m L).side x.val = false := (strip_side m L _).mpr (by omega)
      rw [hs,Bool.not_false]
      exact ha.symm
    · have hs : (strip m L).side x.val = true := by
        apply Bool.eq_true_of_not_eq_false
        rw [strip_side]
        omega
      rw [hs,Bool.not_true]
      exact ha.symm
  right_inv u := by
    refine Prod.ext ?_ rfl
    change (!(strip m L).side (stripPort m L u.1 u.2).val) = u.1
    rw [stripPort_side,Bool.not_not]

def stripLast (m : ℕ+) : Fin m.val :=
  ⟨m.val-1, Nat.sub_lt m.pos zero_lt_one⟩

theorem strip_bind (m L : ℕ+) (b : Bool) (y : ZMod L.val) :
    stripSite m L ((strip m L).bind 0 ((stripCutZero m L).symm (b,y))) =
      (if b then stripLast m else 0,y) := by
  let d := strip m L
  cases b
  · have hs : d.side (stripPort m L false y).val = true := stripPort_side m L false y
    have he := d.origin_right hs
    change stripSite m L (d.origin (stripPort m L false y).val) = (0,y)
    apply Prod.ext
    · apply Fin.ext
      change (d.origin (stripPort m L false y).val).val.1.val = 0
      rw [he]
      change (-1-(stripPort m L false y).val.1).val = 0
      rw [strip_mirror_val,stripPort_val]
      exact Nat.sub_self _
    · change (d.origin (stripPort m L false y).val).val.2 = y
      rw [he]
      rfl
  · have hs : d.side (stripPort m L true y).val = false := stripPort_side m L true y
    have he := d.origin_left hs
    change stripSite m L (d.origin (stripPort m L true y).val) = (stripLast m,y)
    apply Prod.ext
    · apply Fin.ext
      change (d.origin (stripPort m L true y).val).val.1.val = m.val-1
      rw [he,stripPort_val]
      rfl
    · change (d.origin (stripPort m L true y).val).val.2 = y
      rw [he]
      rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
