module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.View

/-! The two independent packet measures are paired in either order.
On points the price ratio cancels before taking the union. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Precision.Raise (attach mix ratio)
open Support (Space Fiber)
open Cluster (Scheme)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {n m : ℕ}
    {X B : Finset Site}
    (g : Scheme F u r H δ m n) (η : Wide) (ht : 1/2+δ+u ≤ 1) (hd : Disjoint X B)

local notation "v" => r*(1/2+δ)

theorem attach_point (x : Fiber F (v) r X) (y : Fiber F (r*u) r B) :
    attach g η ht hd (N.product (Support.point η x) (Support.point η y)) =
      Support.point η (mix g ht hd (x,y)) := by
  simp only [Support.point,map_smul,_root_.smul_apply,N.product_dirac]
  rw [attach,N.push_dirac,smul_smul,smul_smul,ratio]
  refine congrArg (fun c : ℝ => c • N.dirac (mix g ht hd (x,y))) ?_
  have hx := (Slot.price_pos F η.val x.val).ne'
  have hy := (Slot.price_pos F η.val y.val).ne'
  change Slot.price F η.val y.val * Slot.price F η.val x.val *
    (Slot.price F η.val (mix g ht hd (x,y)).val /
      (Slot.price F η.val x.val * Slot.price F η.val y.val)) = _
  rw [mul_comm (Slot.price F η.val y.val),mul_div_cancel₀ _ (mul_ne_zero hx hy)]

theorem tested_attach {L : Space F (v) r (X ∪ B) →L[ℝ] ℝ} (h : Tested L) :
    Tested (L.comp (attach g η ht hd)) := by
  obtain ⟨T,hT⟩ := h
  exact ⟨N.pull (mix g ht hd) (ratio η) (Precision.Raise.measurable_mix g ht hd)
    (Precision.Raise.measurable_ratio η) zero_le_one (Precision.Raise.ratio_le η) T,
    fun _ => hT _⟩

theorem tested_left {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {L : N (A × B) →L[ℝ] ℝ} (h : Tested L) (y : N B) :
    Tested (fun x => L (N.product x y)) := by
  obtain ⟨T,hT⟩ := h
  exact ⟨N.average y T,fun x => (hT _).trans (N.eval_product x y T)⟩

theorem tested_right {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {L : N (A × B) →L[ℝ] ℝ} (h : Tested L) (x : N A) :
    Tested (L.comp (N.product x)) := by
  obtain ⟨T,hT⟩ := h
  exact ⟨N.average x (N.pre Prod.swap measurable_swap T),
    fun y => (hT _).trans (Letter.Period.Magnetic.Initial.swap x y T)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
