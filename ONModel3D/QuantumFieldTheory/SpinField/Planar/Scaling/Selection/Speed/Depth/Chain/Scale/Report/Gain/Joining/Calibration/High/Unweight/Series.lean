module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Unweight.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Unweight.Commute

/-! Compare the entire norm-convergent series of shifted arms, then
the Laurent kernel itself. The finite inverse acts on the identical
bilateral table, before any coefficient extraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Critical Network Network.Flow Network.Flow.Slot
open Eliminate (low)
open Line (move)
open scoped Ring

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η : Wide} (X : Supply κ Q Δ p d u η)
    (hd : 3 ≤ d) (h : Gap σ Q Δ d) (ht : Δ+2*σ ≤ 3)

local notation "E" => Mass X.F u
local notation "B" => X.F.ratio.val
local notation "U" => move 0 (X.T hd)
local notation "L" => X.lower ht

theorem carry (x : Line E) : (X.m.a • (X.magnetic h.room).positive) (U x) = U ((L).positive x) := by
  have hu := (ContinuousLinearMap.apply ℝ (Line E) (U x)).hasSum
    (positive_sum (X.magnetic h.room) X.m.a)
  have hv := (U).hasSum ((ContinuousLinearMap.apply ℝ (Line E) x).hasSum
    (L).summable.hasSum)
  refine hu.unique (hv.congr_fun fun n => ?_)
  apply BoundedContinuousFunction.ext
  intro j
  change move ((n:ℤ)+1) (X.m.a • (X.magnetic h.room).advance n) (U x) j =
    U (move ((n:ℤ)+1) ((L).advance n) x) j
  rw [Line.move_apply,Line.move_apply,Line.move_apply,sub_zero,sub_zero,Line.move_apply]
  exact advance_tilt (X.one_le hd) _ _ (X.restore σ) n _

theorem kernel_tilt (x : Line E) :
    X.loop h X.base (U x) = U ((L).kernel X.c (X.plain hd) (X.ground hd) x) := by
  let r := outer X.h.fit.one X.h.upper η (X.plain hd) (X.ground hd)
  let v := inverse (X.plain hd) η (B^(Δ+2*σ)) (X.ground hd)
  let C := move 0 (X.c.column η)
  have hr (z : Line E) : move 0 X.m.r (U z) = move 0 r z := by
    apply BoundedContinuousFunction.ext
    intro j
    rw [Line.move_apply,Line.move_apply,Line.move_apply,sub_zero,sub_zero]
    exact X.exterior_tilt hd _
  have hc (z : Line (κ → ℝ)) : U (C z) = C z := by
    unfold C
    apply BoundedContinuousFunction.ext
    intro j
    rw [Line.move_apply,Line.move_apply,sub_zero,sub_zero,X.column,Line.move_apply,sub_zero]
  have hu : X.loop h X.base = High.kernel (X.magnetic h.room) X.c X.m.a X.m.v X.m.r := by
    rw [X.ladder,X.row]
    rfl
  rw [hu,High.kernel,X.same_denominator hd h ht]
  change U x + (X.m.a • (X.magnetic h.room).positive) (U x) + (X.m.a • (X.magnetic h.room).positive) (C (v (move 0 X.m.r ((X.m.a • (X.magnetic h.room).positive) (U x))))) =
    U (x + (L).positive x + (L).positive (C (v (move 0 r ((L).positive x)))))
  rw [X.carry hd h ht,hr,map_add (U),map_add (U),← X.carry hd h ht (C _),hc]

theorem remainder_tilt (x : E) (n : ℕ) :
    X.remainder h n X.base (X.T hd x) =
      X.T hd ((L).residual X.c (X.plain hd) n (X.ground hd) x) := by
  have he : Line.atom (X.T hd x) = U (Line.atom x) := by
    apply BoundedContinuousFunction.ext
    intro j
    rw [Line.move_apply,sub_zero,Line.atom_apply,Line.atom_apply]
    split
    · rfl
    exact (map_zero _).symm
  rw [remainder,extract_apply,he,X.kernel_tilt hd h ht,Line.move_apply,sub_zero,
    Room.residual,extract_apply,map_smul,X.restore]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
