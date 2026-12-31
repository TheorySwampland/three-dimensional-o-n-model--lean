module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normal.Closed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Unweight.Grade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Unweight.Window

/-! Exterior marks contribute their own fixed scalar. For the list
of template words that scalar is one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Critical Network Network.Flow
open Network.Flow.Slot (Mass Room Local point pairing readAt outer)
open Network.Flow.Joint.Change (exterior exterior_apply)
open Eliminate (low)
open Letter.Period.Magnetic Initial
open scoped Classical

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η) (hd : 3 ≤ d)

local notation "E" => Mass X.F u

def T := (tilt (X.one_le hd) : E →L[ℝ] E)

def see (O : Family) := pairing X.h.fit.one X.h.upper η O X.o X.base
def old (O : Family) := pairing X.h.fit.one X.h.upper η O (X.plain hd) (X.ground hd)

theorem paired (O : Family) (x : E) :
    X.see O (X.T hd x) = X.m.a^count O.2 * X.old hd O x := by
  have ht : Tested (fun y => X.see O (X.T hd y)) :=
    tested_tilt (X.one_le hd) (readAt X.h.fit.one X.h.upper η O X.o X.base)
  have hs : Tested (fun y => X.m.a^count O.2 * X.old hd O y) :=
    (show Tested (fun y => X.old hd O y) from
      ⟨readAt X.h.fit.one X.h.upper η O (X.plain hd) (X.ground hd),fun _ => rfl⟩).mul _
  refine congrFun (ht.ext_point η hs fun w => ?_) x
  rw [T,tilt_point,atom,see,old,map_smul,smul_eq_mul,Slot.pairing_point,Slot.pairing_point,
    base,ground,X.F.put_slice,X.F.put_slice,X.compare hd,count_join,pow_add,inv_pow]
  have hp := X.m.positive
  field_simp

theorem exterior_tilt (x : E) :
    X.m.r (X.T hd x) =
      outer X.h.fit.one X.h.upper η (X.plain hd) (X.ground hd) x := by
  funext i
  rw [X.row,exterior_apply,Slot.outer_apply,Slot.row,_root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  let O := X.F.topWord j Frame.unit.2
  have he : count O.2 = 0 := Finset.sum_eq_zero fun l _ => X.F.topWord_plain j _ l
  change X.see O (X.T hd x) * _ = X.F.ends.left i j * X.old hd O x
  rw [X.paired,he,pow_zero,one_mul,mul_comm]

theorem column (b : κ → ℝ) : X.T hd (X.c.column η b) = X.c.column η b := by
  rw [X.c.column_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_sum]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul,T,tilt_point,atom_unmarked]
  exact Finset.sum_eq_zero fun l _ => X.F.lowWord_plain j l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
