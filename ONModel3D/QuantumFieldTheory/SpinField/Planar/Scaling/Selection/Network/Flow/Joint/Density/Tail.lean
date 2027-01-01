module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Crest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Core

/-! The finite border uses the vacuum crown and the unit hull. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open MeasureTheory Module
open QFTInfra.Foundation (Point)
open Letter.Period Letter.Period.Magnetic.Germ

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    {N : Tuning κ}
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (ha : Room.Ample F N F.bound) (hf : Fit F)

local notation "R₀" => Separated.Quotient D M
local notation "Z₀" => word D M π o u x

open Flow.Frame (unit)

variable (E : F.Quantity o (Frame.Place r)) (he : E.weight = F.placed r)

def unitExterior (N : Tuning κ) (b : Fin F.ends.count) :=
  F.exterior N E he (F.flat o) rfl (F.core' b) (F.measurable_core' b) id measurable_id 1 Weight.one

include hx h₀ ha

set_option maxHeartbeats 800000 in
theorem tail (b : Fin F.ends.count) :
    result D M π T u x (F.tail N E he) b =
      result D M π T u x (unitExterior E he N b) unit := by
  erw [Frame.tail,result_sum D M π T hx h₀]
  have hu (w : Fin F.ends.count) (i : Fin r) :
      Weight.Pays Weight.one Weight.one
        (fun p : Fin F.ends.count × Fin r => if p.1 = w then 1 else 0) F.bound (b,i) := by
    apply Room.same_weight
    split_ifs
    · exact abs_one.trans_le ha.bounds.one
    exact abs_zero.trans_le F.bound_nonneg
  have hw (w : Fin F.ends.count) :
      result D M π T u x (F.scale ((unitExterior E he N w).pull
        (fun q : Fin F.ends.count × Fin r => (unit,q.2)) .of_discrete) Weight.one
        (fun q => if q.1 = w then 1 else 0) .of_discrete) b =
      (if b = w then (1:ℝ) else 0) • result D M π T u x (unitExterior E he N w) unit := by
    apply result_scale D M π T hx h₀
    intro i W
    exact paid W _ _ _ _ (b,i) (hu w i)
  change (∑ w, result D M π T u x (F.scale ((unitExterior E he N w).pull
      (fun q : Fin F.ends.count × Fin r => (unit,q.2)) .of_discrete) Weight.one
      (fun q => if q.1 = w then 1 else 0) .of_discrete) b) = _
  simp [hw,ite_smul]

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

omit ha in
set_option maxHeartbeats 800000 in
theorem hollowed (hp : F.Paid N F.bound) (i : κ) (j : Fin 1) :
    π (read o u x D M (F.hollowed o) (i,j)) =
      ∑ b, F.ends.left i b • π (read o u x D M (F.crest o b false) (vacant,unit)) := by
  erw [Frame.hollowed,summed D M π hx h₀]
  refine Finset.sum_congr rfl fun b _ => ?_
  apply constant D M π _ _ (analytic o u hx h₀ (F.crest o b false) (vacant,unit))
  intro z
  exact paid (chart o u x z) _ _ _ _ (i,j) (Room.same_weight Weight.one
    (m := fun q : κ × Fin 1 => F.ends.left q.1 b) (p := (i,j)) (hp.outer b i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
