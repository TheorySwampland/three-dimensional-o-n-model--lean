module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Unweight.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Normalize

/-! At the first magnetic gap the old table and the adjusted one
define exactly the same operator on the bilateral coordinate space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Critical Network Network.Flow Network.Flow.Slot
open Eliminate (low)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {η : Wide}

theorem table_one (o : F.Tables) (x : Table.Map F.Tone) :
    table 1 o η x = ladders o η x := by
  refine Table.ext fun i => ?_
  rw [table,adjust,pullback_apply,ite_self,one_mul,id_eq]

namespace Supply

variable {Q : FieldLaw 2} {Δ p d u σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

theorem lower (ht : Δ+2*σ ≤ 3) : Room X.F u η (X.F.ratio.val^(Δ+2*σ)) := by
  refine ⟨X.h.fit,X.h.upper,X.h.lower,X.h.width,Real.rpow_pos_of_pos X.F.ratio.property _,?_⟩
  rw [← Real.rpow_ofNat]
  exact Real.rpow_le_rpow_of_exponent_le X.large.le ht

def ground (hd : 3 ≤ d) := X.F.slice (X.plain hd) η.width

theorem same_denominator (hd : 3 ≤ d) (h : Gap σ Q Δ d) (ht : Δ+2*σ ≤ 3) :
    denominator X.F (X.discount σ) X.m.v =
      denominator X.F (X.F.ratio.val^(Δ+2*σ)) (ladders (X.plain hd) η (X.ground hd)) := by
  let V := Flow.reference (Equator.Rigid.normalizedKernel Q) Δ X.k X.F.protect X.F.ratio.val
  have hv : Steady X.F.cost X.F.period_pos (X.plain hd) (weight 1 V) := by
    intro v
    rw [X.ordinary_sheet hd v]
    funext w
    rw [weight,one_pow,one_mul]
  have hs := X.magnetic h.room
  have hu := X.lower ht
  rw [High.denominator_eq X.F hs.radius.le hs.small X.m.v X.m.direct X.m.ladder,X.restore,
    X.dilation,← table_one,ground,High.denominator_eq X.F hu.radius.le hu.small _
    (table_direct X.valid hv η) (table_ladder X.valid hv η),one_mul]

theorem window (s : Spectrum Q Δ) (hd : 3 ≤ d) (h : Gap σ Q Δ d) (ht : Δ+2*σ ≤ 3) :
    SpectralWindow (X.plain hd) η Δ (X.F.ratio.val^(Δ+2*σ)) := by
  refine ⟨Slot.gauge η X.valid (X.ordinary_sheet hd),
    Real.rpow_lt_rpow_of_exponent_lt X.large (by linarith only [h.positive]),?_⟩
  exact (X.same_denominator hd h ht) ▸ X.magnetic_unit s h

end Supply
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
