module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Mass

/-! Put the entire stationary letter in its microscopic cell.
The dilation is a fixed lattice power, so it preserves tuning
and costs one fixed price factor independently of the block depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space point unit)
open Network.Flow.Slot (price price_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y Z : Finset Site}
    {η θ : Wide} {l k m n : ℕ}

open Letter.Period.Magnetic.Placement (place local_place place_price measurable_place)
open Letter.Period.Magnetic.Report (vacuum)
open Acceleration.Lag (priceFactor priceFactor_pos)
open Network.Flow.Slot (Mass Local)

namespace Shrink

variable (n : ℕ) (h : u < 1/2) (hp : 1 ≤ F.protect)
local notation "d" => Subtype.val (Slot.scale F n)

def graph (x : Slot.Local F u) : Fiber F (d/2) d {0} :=
  ⟨place 0 (Slot.scale F n) x.val,Acceleration.Support.origin.mpr
    (local_place x.property (Slot.scale_lattice F n) (by
      rw [norm_zero,zero_add]
      exact (mul_le_mul_of_nonneg_left h.le (Slot.scale F n).property.le).trans_eq
        (by rw [mul_one_div])))⟩

theorem measurable_graph : Measurable (graph (F := F) n h) :=
  ((measurable_place _ _).comp measurable_subtypeVal).subtype_mk

def ratio (η : Wide) (x : Slot.Local F u) :=
  Slot.price F η.val (graph n h x).val / Slot.price F η.val x.val

theorem measurable_ratio (η : Wide) : Measurable (ratio (F := F) n h η) :=
  ((Slot.measurable_price F η.val).comp (measurable_subtypeVal.comp
    (measurable_graph n h))).div ((Slot.measurable_price F η.val).comp measurable_subtypeVal)

include hp in
theorem ratio_bound (η : Wide) (x : Slot.Local F u) :
    |ratio n h η x| ≤ priceFactor F η n := by
  rw [ratio,abs_of_pos (div_pos (Slot.price_pos _ _ _) (Slot.price_pos _ _ _)),
    div_le_iff₀ (Slot.price_pos _ _ _)]
  exact place_price _ _ x.property hp h η.nonneg (Slot.scale_le_one F n)

def push (η : Wide) : Mass F u →L[ℝ] Space F (d/2) d {0} :=
  N.push (graph n h) (ratio n h η) (measurable_graph n h)
    (measurable_ratio n h η) (priceFactor_pos F η n).le (ratio_bound n h hp η)

theorem norm_push (η : Wide) : ‖push n h hp η‖ ≤ priceFactor F η n :=
  N.norm_push_le _ _ _ _ _ _

theorem push_point (η : Wide) (x : Slot.Local F u) :
    push n h hp η (Slot.point η x) = point η (graph n h x) := by
  rw [Slot.point,push,map_smul,N.push_dirac,smul_smul,ratio,point]
  exact congrArg (fun z : ℝ => z • N.dirac (graph n h x))
    (mul_div_cancel₀ _ (Slot.price_pos _ _ _).ne')

theorem push_vacuum (η : Wide) :
    push n h hp η (vacuum F u η) = point η (unit F (d/2) d {0}) := by
  rw [vacuum,push_point]
  apply congrArg (point η)
  apply Subtype.ext
  exact Sigma.ext rfl (heq_of_eq (funext fun i => Fin.elim0 i))

theorem push_sum {A : Type} [Fintype A] {U : A → Mass F u}
    (hU : ∑ i, U i = vacuum F u η) :
    ∑ i, push n h hp η (U i) = point η (unit F (d/2) d {0}) := by
  rw [← map_sum,hU,push_vacuum]

end Shrink

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
