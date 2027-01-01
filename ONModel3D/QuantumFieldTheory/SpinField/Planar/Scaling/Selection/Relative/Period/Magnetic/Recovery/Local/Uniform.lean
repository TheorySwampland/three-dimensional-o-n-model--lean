module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Integral


/-! Integrating a moving placement first is a bounded linear
operation on the entire input measure. Thus the window product is
continuous in the original strong graph norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local

open MeasureTheory Network Network.Flow Module
open UniqueCFT.Rigidity.Arc (Jet)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ A : Type} {F : Network.Flow.Frame κ} {u q v s : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a : Spacing}


namespace Window

variable (h : Window F q u k S a) (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2)

local notation "X" => Fin (k+1) → Flow.Slot.Local F q

include h in
theorem constant : Integrable (fun _ => (a.val^3)⁻¹) (region S) := by
  let := finite_region h.measurable h.finite
  exact integrable_const _

def law := N.density h.constant

theorem law_apply (t : Table.Map S) :
    N.eval S h.law t = ∫ y, (a.val^3)⁻¹ * t y ∂region S := rfl

include hA hq in
theorem bounded (z : S × X) : |(h.layout z.1).ratio z.2 η.val| ≤ tariff F h.scales η.val :=
  ((h.layout z.1).ratio_le z.2 hA hq η.nonneg).trans_eq (h.motion.cost z.1 _)

def productMove : N (S × X) →L[ℝ] Mass F u :=
  N.push _ _ h.motion.joint (h.motion.ratio η.val)
    (tariff_pos F h.scales η.val).le (h.bounded η hA hq)

def transfer : N X →L[ℝ] Mass F u :=
  (h.productMove η hA hq).comp (N.product h.law)

theorem transfer_eval (μ : N X) (t : Table.Map (Flow.Slot.Local F u)) :
    N.eval _ (h.transfer η hA hq μ) t =
      ∫ y, (a.val^3)⁻¹ * N.eval _ ((h.layout y).move η hA hq μ) t ∂region S := by
  rw [transfer,ContinuousLinearMap.comp_apply,productMove,N.eval_push,N.eval_product,law_apply]
  have aux (u : Table.Map (S × X)) (y : S) :
      N.average μ u y = N.eval _ μ (N.slice y u) := N.average_apply _ _ _
  simp_rw [show ∀ y : S, N.eval _ ((h.layout y).move η hA hq μ) t =
      N.average μ ((N.pull _ _ h.motion.joint (h.motion.ratio η.val)
        (tariff_pos F h.scales η.val).le (h.bounded η hA hq)) t) y by
    intro y
    rw [aux,Layout.move,N.eval_push]
    refine congrArg (N.eval _ μ) (Table.ext fun x => ?_)
    rw [N.slice_apply]
    rfl]

def product : Mass F q [×(k+1)]→L[ℝ] Mass F u :=
  (h.transfer η hA hq).compContinuousMultilinearMap (N.tensor _ _)

theorem product_apply (x : Fin (k+1) → Mass F q) :
    h.product η hA hq x = h.insert η hA hq x := by
  refine N.ext fun t => ?_
  change N.eval _ (h.transfer η hA hq (N.tensor _ _ x)) t = _
  rw [transfer_eval,insert,map_smul,_root_.smul_apply,smul_eq_mul,Dominated.eval,
    integral_const_mul]
  rfl

theorem continuous : Continuous (h.insert η hA hq) := by
  rw [← funext (h.product_apply η hA hq)]
  exact (h.product η hA hq).cont

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local
end
