module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Unweight.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Width

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Critical Network Network.Flow Network.Flow.Slot
open Eliminate (low)
open Letter.Period.Magnetic
variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η : Wide} (X : Supply κ Q Δ p d u η)
    (hd : 3 ≤ d) (h : Gap σ Q Δ d) (ht : Δ+2*σ ≤ 3)

local notation "E" => Mass X.F u
local notation "B" => X.F.ratio.val
local notation "L" => X.lower ht
variable (s : Spectrum Q Δ) (k : ℕ)

include s in
theorem first_tilt (I : Fin 2 → E) :
    X.first h k X.base (fun i => X.T hd (I i)) =
      (L).first X.c (X.plain hd) k (X.ground hd) I := by
  rw [Room.first_apply,first,_root_.smul_apply,_root_.sum_apply,smul_eq_mul]
  have hf : factor X.o η X.base = factor (X.plain hd) η (X.ground hd) :=
    X.gauge.initial.trans (X.window s hd h ht).gauge.initial.symm
  rw [hf]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  change X.see (Room.far X.F k i)
      (X.T hd (I i) - X.remainder h 0 X.base (X.T hd (I i))) = _
  have he : count (Room.far X.F k i).2 = 0 := Finset.sum_eq_zero fun _ _ => rfl
  rw [X.remainder_tilt hd h ht,← map_sub,X.paired,he,pow_zero,one_mul]
  rfl

theorem leg_tilt (i : Fin 2) :
    (X.replacement h s k).leg i (X.replacement h s k).base =
      X.T hd ((L).phi X.c (X.plain hd) i (X.ground hd)) := by
  rw [X.leg,Room.phi,ground,(X.window s hd h ht).gauge.height,map_smul,T,
    tilt_point,atom_unmarked]
  · rfl
  exact Finset.sum_eq_zero fun _ _ => rfl

theorem projected_tilt (I : Fin 2 → E) (c : Fin 2) (n : ℕ) :
    Initial.projected (X.replacement h s k) (fun i => X.T hd (I i)) c n =
      X.T hd ((L).replacement X.c (X.plain hd) k n c (X.ground hd) I) := by
  rw [Initial.projected,Report.Replacement.main_apply,X.leg_tilt hd h ht s k,
    Room.replacement_apply,map_add,map_smul,map_smul]
  have hf : factor X.o η X.base = factor (X.plain hd) η (X.ground hd) :=
    X.gauge.initial.trans (X.window s hd h ht).gauge.initial.symm
  change ((factor X.o η X.base)⁻¹)^n •
    (X.first h k X.base (fun i => X.T hd (I i)) • _) + X.remainder h n X.base (X.T hd (I c)) = _
  rw [hf,X.first_tilt hd h ht s k,X.remainder_tilt hd h ht]
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
