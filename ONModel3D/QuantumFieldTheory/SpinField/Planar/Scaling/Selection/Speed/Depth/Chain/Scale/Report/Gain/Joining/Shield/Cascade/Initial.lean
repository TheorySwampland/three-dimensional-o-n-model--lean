module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Wall.Local

/-! Use the reverse free-box estimate only at the start. Subsequent steps may discard the new outermost factor when pricing the earlier product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade

open Critical NonGaussian Filter MeasureTheory
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
local notation "Φ" => Field 2
open Stress.Fixed Stress.Fixed.Construction
open Shell (mirror mirror_nonneg)
open Construction.Reverse (Test)
open Real (exp)

variable {ν : ProbabilityMeasure Ω} {P : FieldLaw 2}
    {T C B γ c D H α₀ η : ℝ} {a : Strip T} {p j k l m : ℕ} {X Y : Observable}

theorem Realization.initial (v : Realization ν P a) (hT : 4 ≤ T) (hj : j < a.count)
    (he : Rare P a η) (hη : η < exp (-H)) (hH : 0 ≤ H)
    (hr : ReverseMoment ν γ c C) :
    ∀ᶠ k in atTop, prediction (history (v.probe k) j) (v.scale k j) ≤ C*exp (-(c*H^γ)) := by
  filter_upwards [v.whole hT hj,v.mean_le hT hj he hη,(v.large j hj).eventually hr,
    (v.large j hj).eventually_gt_atTop 0] with k ht hm hp hk
  rw [Reflect.Wall.positive_prediction hk ht.bounded (fun σ => (ht.range σ).1)]
  exact hp _ ht.measurable ht.support ht.range H hH hm

theorem Realization.discard (v : Realization ν P a) (hT : 4 ≤ T) (hj : j+1 < a.count) :
    ∀ᶠ k in atTop, prediction (history (v.probe k) (j+1)) (v.scale k (j+1)) ≤
      prediction (history (v.probe k) j) (v.scale k (j+1)) := by
  filter_upwards [v.whole hT hj,v.whole hT (Nat.lt_of_succ_lt hj),v.each hj,
    (v.large (j+1) hj).eventually_gt_atTop 0] with k ht hs hu hk
  rw [Reflect.Wall.positive_prediction hk ht.bounded (fun σ => (ht.range σ).1),
    Reflect.Wall.positive_prediction hk hs.bounded (fun σ => (hs.range σ).1)]
  refine integral_mono (ht.bounded.integrable _) (hs.bounded.integrable _) fun σ => ?_
  rw [history_succ,Pi.mul_apply]
  exact mul_le_of_le_one_right (hs.range σ).1 (hu.range σ).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
end
