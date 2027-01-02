module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Adjust.Slot

/-! Retain the unshifted sum while representing an additional one-period difference at the two adjacent actual times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open Network.Flow (Wide Frame)
open scoped Topology

variable {P : Type*} [MeasurableSpace P] {τ : ℝ}


variable {κ : Type*} {F : Frame κ} {o : F.Tables} {S : F.Quantity o P}
    {A : F.Tables → Table.Map (Wide × P)}
open Adjust (slot slot_apply slot_sum)

def Flat.adjust (h : Flat τ S) (hτ : 0 < τ) (ha : AnalyticAt ℝ A o) : Flat τ S where
  map T := h.map T + slot τ 1 (A T) - slot τ 0 (A T)
  analytic := (h.analytic.add (((slot τ 1).analyticAt _).comp ha)).sub
    (((slot τ 0).analyticAt _).comp ha)
  sum T u p := by
    have ht := ((h.sum T u p).add (slot_sum hτ 1 (A T) u p)).sub (slot_sum hτ 0 (A T) u p)
    rw [add_sub_cancel_right] at ht
    refine ht.congr_fun fun n => ?_
    change τ^n.natAbs * 1 *
      (h.map T (u,n,p) + slot τ 1 (A T) (u,n,p) - slot τ 0 (A T) (u,n,p)) = _
    rw [mul_sub,mul_add]

theorem Flat.adjust_apply (h : Flat τ S) (hτ : 0 < τ) (ha : AnalyticAt ℝ A o)
    (T : F.Tables) (u : Wide) (n : ℤ) (p : P) :
    (Flat.adjust h hτ ha).map T (u,n,p) =
      h.map T (u,n,p) + (if n = 1 then τ⁻¹ * A T (u,p) else 0) -
        (if n = 0 then A T (u,p) else 0) := by
  change h.map T (u,n,p) + slot τ 1 (A T) (u,n,p) - slot τ 0 (A T) (u,n,p) = _
  simp only [slot_apply,Int.natAbs_one,Int.natAbs_zero,pow_one,pow_zero,inv_one,
    ite_mul,zero_mul,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time
end
