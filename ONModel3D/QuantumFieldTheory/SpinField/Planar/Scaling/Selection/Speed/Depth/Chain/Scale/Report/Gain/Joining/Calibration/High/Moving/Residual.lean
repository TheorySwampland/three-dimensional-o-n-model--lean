module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Moving.Window

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Critical Network Network.Flow
open Network.Flow.Slot (Mass Room Local point pairing readAt outer)
open Network.Flow.Joint.Change (exterior exterior_apply)
open Eliminate (low)
open Letter.Period.Magnetic Initial
open scoped Classical

variable {Q : FieldLaw 2} {Δ p d u σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η) (hd : 3 ≤ d) (w₀ : Table.Map X.F.Tone)

local notation "E" => Mass X.F u



def viewNew (O : Family) := pairing X.h.fit.one X.h.upper η O X.o w₀
def viewOld (O : Family) := pairing X.h.fit.one X.h.upper η O (X.ordinaryTable hd w₀) (X.origin hd w₀)

theorem paired_at (O : Family) (x : E) :
    X.viewNew w₀ O (X.T hd x) = X.m.a^count O.2 * X.viewOld hd w₀ O x := by
  have ht : Tested (fun y => X.viewNew w₀ O (X.T hd y)) :=
    tested_tilt (X.one_le hd) (readAt X.h.fit.one X.h.upper η O X.o w₀)
  have hs : Tested (fun y => X.m.a^count O.2 * X.viewOld hd w₀ O y) :=
    (show Tested (fun y => X.viewOld hd w₀ O y) from
      ⟨readAt X.h.fit.one X.h.upper η O (X.ordinaryTable hd w₀) (X.origin hd w₀),fun _ => rfl⟩).mul _
  refine congrFun (ht.ext_point η hs fun w => ?_) x
  rw [T,tilt_point,atom,viewNew,viewOld,map_smul,smul_eq_mul,Slot.pairing_point,Slot.pairing_point,
    origin,X.F.put_slice,X.ordinary_value hd w₀,count_join,pow_add,inv_pow]
  have hp := X.m.positive
  field_simp

theorem exterior_at (x : E) :
    exterior X.F X.h X.o w₀ (X.T hd x) =
      outer X.h.fit.one X.h.upper η (X.ordinaryTable hd w₀) (X.origin hd w₀) x := by
  funext i
  rw [exterior_apply,Slot.outer_apply,Slot.row,_root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  let O := X.F.topWord j Frame.unit.2
  have he : count O.2 = 0 := Finset.sum_eq_zero fun l _ => X.F.topWord_plain j _ l
  change X.viewNew w₀ O (X.T hd x) * _ = X.F.ends.left i j * X.viewOld hd w₀ O x
  rw [X.paired_at,he,pow_zero,one_mul,mul_comm]

open Network.Flow.Slot (Line Transfer inverse)
open scoped Ring

variable (h : Gap σ Q Δ d) (ht : Δ+2*σ ≤ 3)
    (hw : Slot.denominator X.F (X.discount σ) (table X.m.a X.o η w₀) =
      Slot.denominator X.F (X.F.ratio.val^(Δ+2*σ))
        (Slot.ladders (X.ordinaryTable hd w₀) η (X.origin hd w₀)))

include hw

local notation "B" => X.F.ratio.val
local notation "U" => Line.move 0 (X.T hd)
local notation "L" => X.lower ht

theorem kernel_at (x : Line E) :
    X.loop h w₀ (U x) = U ((L).kernel X.c (X.ordinaryTable hd w₀) (X.origin hd w₀) x) := by
  let r := outer X.h.fit.one X.h.upper η (X.ordinaryTable hd w₀) (X.origin hd w₀)
  let v := inverse (X.ordinaryTable hd w₀) η (B^(Δ+2*σ)) (X.origin hd w₀)
  let C := Line.move 0 (X.c.column η)
  have hr (z : Line E) : Line.move 0 (exterior X.F X.h X.o w₀) (U z) = Line.move 0 r z := by
    apply BoundedContinuousFunction.ext
    intro j
    rw [Line.move_apply,Line.move_apply,Line.move_apply,sub_zero,sub_zero]
    exact X.exterior_at hd w₀ _
  have hc (z : Line (κ → ℝ)) : U (C z) = C z := by
    unfold C
    apply BoundedContinuousFunction.ext
    intro j
    rw [Line.move_apply,Line.move_apply,sub_zero,sub_zero,X.column,Line.move_apply,sub_zero]
  rw [loop,High.kernel,hw]
  change U x + (X.m.a • (X.magnetic h.room).positive) (U x) + (X.m.a • (X.magnetic h.room).positive) (C (v (Line.move 0 (exterior X.F X.h X.o w₀) ((X.m.a • (X.magnetic h.room).positive) (U x))))) =
    U (x + (L).positive x + (L).positive (C (v (Line.move 0 r ((L).positive x)))))
  rw [X.carry hd h ht,hr,map_add (U),map_add (U),← X.carry hd h ht (C _),hc]

theorem remainder_at (x : E) (n : ℕ) :
    X.remainder h n w₀ (X.T hd x) =
      X.T hd ((L).residual X.c (X.ordinaryTable hd w₀) n (X.origin hd w₀) x) := by
  have he : Line.atom (X.T hd x) = U (Line.atom x) := by
    apply BoundedContinuousFunction.ext
    intro j
    rw [Line.move_apply,sub_zero,Line.atom_apply,Line.atom_apply]
    split
    · rfl
    exact (map_zero _).symm
  rw [remainder,Slot.extract_apply,he,X.kernel_at hd w₀ h ht hw,Line.move_apply,sub_zero,
    Room.residual,Slot.extract_apply,map_smul,X.restore]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
