module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Panel
import Mathlib.Tactic.Linarith

/-! Leave a fixed number of radial steps unused, then
shrink the graph into the prescribed collar. This last move
has no cost depending on the chosen block depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Network.Flow.Slot (price price_pos scale shrinkBy Mass Local Room Placement)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (place measurable_place local_place place_price
  shift translate marks_shift)
open Calibration.High (Panel)
variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {p : Placement F u}
    {a n : ℕ}

structure Cut (F : Frame κ) (u : ℝ) (a : ℕ) where
  z : Point 2
  inside : ‖z‖ + (scale F a).val * u ≤ u

def priceFactor (F : Frame κ) (η : Wide) (a : ℕ) :=
  (scale F a).val^(-Letter.Period.Magnetic.Placement.loss F η.val)

theorem priceFactor_pos (F : Frame κ) (η : Wide) (a : ℕ) :
    0 < priceFactor F η a := Real.rpow_pos_of_pos (scale F a).property _

namespace Cut

variable (c : Cut F u a) (h : Room F u η γ)

def label (x : Local F u) : Local F u :=
  ⟨Letter.Period.Magnetic.Placement.place c.z (scale F a) x.val,local_place x.property (Slot.scale_lattice F a) c.inside⟩

theorem measurable : Measurable c.label :=
  ((measurable_place _ _).comp measurable_subtypeVal).subtype_mk

def ratio (η : Wide) (x : Local F u) := Slot.price F η.val (c.label x).val / Slot.price F η.val x.val

theorem measurable_ratio (η : Wide) : Measurable (c.ratio η) :=
  ((Slot.measurable_price F η.val).comp
    (measurable_subtypeVal.comp c.measurable)).div
      ((Slot.measurable_price F η.val).comp measurable_subtypeVal)

include h in
theorem ratio_bound (x : Local F u) : |c.ratio η x| ≤ priceFactor F η a := by
  rw [ratio,abs_of_pos (div_pos (Slot.price_pos _ _ _) (Slot.price_pos _ _ _)),
    div_le_iff₀ (Slot.price_pos _ _ _)]
  exact place_price c.z _ x.property h.fit.one h.upper η.nonneg (Slot.scale_le_one F a)

def push : Mass F u →L[ℝ] Mass F u :=
  N.push c.label (c.ratio η) c.measurable (c.measurable_ratio η) (priceFactor_pos F η a).le
    (c.ratio_bound h)

theorem norm_push : ‖c.push h‖ ≤ priceFactor F η a := N.norm_push_le _ _ _ _ _ _

theorem point (x : Local F u) : c.push h (Slot.point η x) = Slot.point η (c.label x) := by
  rw [Slot.point,push,map_smul,N.push_dirac,smul_smul,ratio,Slot.point]
  exact congrArg (fun z : ℝ => z • N.dirac (c.label x))
    (mul_div_cancel₀ _ (Slot.price_pos _ _ _).ne')

theorem atom (b : ℝ) (x : Local F u) :
    c.push h (Calibration.High.atom b η x) = Calibration.High.atom b η (c.label x) := by
  have hc : count (c.label x).val.2 = count x.val.2 := by
    rw [← count_scale (scale F a) x.val.2]
    simp only [label,Letter.Period.Magnetic.Placement.place,Letter.Period.Magnetic.Placement.translate,shrinkBy,count,Function.comp_apply,marks_shift]
    rfl
  rw [Calibration.High.atom,Calibration.High.atom,map_smul,c.point h,hc]

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag
end
