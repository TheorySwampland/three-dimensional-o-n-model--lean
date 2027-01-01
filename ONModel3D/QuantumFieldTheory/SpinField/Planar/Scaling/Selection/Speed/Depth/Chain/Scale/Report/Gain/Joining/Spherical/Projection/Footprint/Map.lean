module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Pick
import Mathlib.Tactic.Positivity

/-! Truncate the weight only outside the class of plain input
diagrams. The resulting map is a contraction at every site and
its action on bounded measurable test functions is explicit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open QFTInfra.Foundation (Point radius)
open Atlas (Space)
open MeasureTheory Set Metric
open scoped ENNReal

namespace Footprint

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open Registration
open Registration.Arm (Anchor)
open Mixed (Graph)

variable {κ : Type} {F F' : Frame κ} {u s K C ε : ℝ}
    {v : Space} {ρ a : Spacing} {M : Model F}

section

def ratio (M : Model F) (F' : Frame κ) (u s : ℝ) (h : Anchor v) (ρ : Spacing) (C ε : ℝ)
    (x : Slot.Local F' u) :=
  min 1 (M.price s (realize h ρ x.val) / Micro.tariff F' C ε x.val)

theorem measurable_ratio (M : Model F) (F' : Frame κ) (u s : ℝ) (h : Anchor v) (ρ : Spacing)
    (C ε : ℝ) : Measurable (ratio M F' u s h ρ C ε) := by
  have he : Measurable (Micro.tariff F' C ε) :=
    ((measurable_from_nat (f := fun m => C^m)).comp measurable_length).mul
      ((Slot.measurable_size F').const_mul ε).exp
  exact measurable_const.min (((M.measurable_price s).comp
    ((measurable_realize h ρ).comp measurable_subtypeVal)).div (he.comp measurable_subtypeVal))

end

variable (h : Anchor v) (e : Price M F' C ε)

include e in
theorem ratio_le (x : Slot.Local F' u) : |ratio M F' u s h ρ C ε x| ≤ 1 := by
  have hc := M.cost_pos.trans_le e.cost
  have h₀ : 0 < Micro.tariff F' C ε x.val := mul_pos (pow_pos hc _) (exp_pos _)
  unfold ratio
  rw [abs_of_pos (lt_min one_pos (div_pos (M.price_pos _ _) h₀))]
  exact min_le_left ..

def send (u s : ℝ) (ρ : Spacing) (e : Price M F' C ε) : Slot.Mass F' u →L[ℝ] N Graph :=
  N.push (fun x => realize h ρ x.val) (ratio M F' u s h ρ C ε)
    ((measurable_realize h ρ).comp measurable_subtypeVal) (measurable_ratio ..)
    zero_le_one (ratio_le h e)

theorem send_bound : ‖send h u s ρ e‖ ≤ 1 := N.norm_push_le _ _ _ _ _ _

theorem send_atom (x : Slot.Local F' u)
    (hx : M.price s (realize h ρ x.val) ≤ Micro.tariff F' C ε x.val) :
    send h u s ρ e (Micro.copy C ε x) = M.raw s (realize h ρ x.val) := by
  have ht : 0 < Micro.tariff F' C ε x.val := (M.price_pos _ _).trans_le hx
  rw [send,Micro.copy,map_smul,N.push_dirac,smul_smul,ratio,
    min_eq_right ((div_le_iff₀ ht).mpr (by rw [one_mul]; exact hx)),mul_div_cancel₀ _ ht.ne']
  rfl

theorem send_test (T : Table.Map Graph) :
    ∃ L : Table.Map (Slot.Local F' u), ∀ y : Slot.Mass F' u,
      N.eval _ (send h u s ρ e y) T = N.eval _ y L := by
  unfold send
  exact ⟨_,fun _ => N.eval_push ..⟩

end Footprint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
