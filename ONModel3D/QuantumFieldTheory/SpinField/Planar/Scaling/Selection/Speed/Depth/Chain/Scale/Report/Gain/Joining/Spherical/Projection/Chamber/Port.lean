module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Hemisphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Adjust
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Port
import Mathlib.Tactic.Positivity

/-! The sheet basis uses one microscopic companion on each chosen
face, followed by the physical reflection. There is no metric loss at that reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Atlas (Cell)
open Projection.Carrier (State)
open scoped Classical

variable {W G : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {ε H k : ℝ} {n : ℕ}

local notation "C" => State W (sheet ε)

set_option maxHeartbeats 1000000

variable (A : Cell n → W →L[ℝ] sheet ε) (hA : ∀ i, ‖A i‖ ≤ H) (hk : 1+H ≤ k)

def pack (i : Cell n) : C ≃L[ℝ] C :=
  (Carrier.adapted (A (Orientation.choose i))).trans (rotate (side ε i)).toContinuousLinearEquiv

theorem pack_apply (i : Cell n) (x : C) :
    pack A i x = rotate (side ε i) (Carrier.adapted (A (Orientation.choose i)) x) := rfl

theorem pack_mirror (i : Cell n) (x : C) :
    rotate (reversal ε) (pack A i.mirror x) = pack A i x := by
  rw [pack_apply,pack_apply,Orientation.choose_mirror,rotation_mirror]

private theorem inverse_norm (P : G ≃L[ℝ] G) (U : G ≃ₗᵢ[ℝ] G)
    (h : ‖P.symm.toContinuousLinearMap‖ ≤ k) :
    ‖(P.trans U.toContinuousLinearEquiv).symm.toContinuousLinearMap‖ ≤ k := by
  have hk := (norm_nonneg P.symm.toContinuousLinearMap).trans h
  refine ContinuousLinearMap.opNorm_le_bound _ hk fun x => ?_
  exact (P.symm.toContinuousLinearMap.le_of_opNorm_le h (U.symm x)).trans_eq
    (congrArg (k * ·) (U.symm.norm_map x))

private theorem direct_norm (P : G ≃L[ℝ] G) (U : G ≃ₗᵢ[ℝ] G)
    (h : ‖P.toContinuousLinearMap‖ ≤ k) :
    ‖(P.trans U.toContinuousLinearEquiv).toContinuousLinearMap‖ ≤ k := by
  have hk := (norm_nonneg P.toContinuousLinearMap).trans h
  refine ContinuousLinearMap.opNorm_le_bound _ hk fun x => ?_
  exact (U.norm_map (P x)).trans_le (P.toContinuousLinearMap.le_of_opNorm_le h x)

def port : Canvas.Port (fun _ : Finset (Cell n) => C) C k where
  pack := pack A
  left i := by
    apply inverse_norm (Carrier.adapted (A (Orientation.choose i))) (rotate (side ε i))
    change ‖Carrier.adjust (-A (Orientation.choose i))‖ ≤ k
    refine (Carrier.adjust_norm _).trans ?_
    rw [norm_neg]
    exact (add_le_add le_rfl (hA _)).trans hk
  right i := by
    apply direct_norm (Carrier.adapted (A (Orientation.choose i))) (rotate (side ε i))
    change ‖Carrier.adjust (A (Orientation.choose i))‖ ≤ k
    exact (Carrier.adjust_norm _).trans ((add_le_add le_rfl (hA _)).trans hk)

def reverse (c : Canvas (Cell n)) (hv : ∀ t ∈ c.live, @Finset.image _ _
    (fun x y => Classical.propDecidable (x = y)) Cell.mirror t ∈ c.live) :
    Canvas.Reversal c (fun _ => C) Cell.mirror where
  twice := Cell.mirror_mirror
  valid := hv
  map _ _ := rotate (reversal ε)

theorem port_compatible (c : Canvas (Cell n)) (hv : ∀ t ∈ c.live, @Finset.image _ _
    (fun x y => Classical.propDecidable (x = y)) Cell.mirror t ∈ c.live) :
    (reverse c hv).Compatible (port A hA hk) := by
  intro x y
  change rotate (reversal ε) (c.atSet ℝ _ (({x} : Finset _).image Cell.mirror)
    (c.put _ (port A hA hk) y)) = pack A x (y x.mirror)
  rw [Finset.image_singleton,c.read_one]
  exact pack_mirror A x _

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
