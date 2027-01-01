module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Transfer

/-! Two homogeneous past histories agree before the cut as soon
as the fixed reference probe takes the same value on both. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

variable {E V U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {A : ℕ → E →L[ℝ] E} {T : Line E →L[ℝ] Line E}
    {F : V →L[ℝ] E} {C : V →L[ℝ] V} {r : E →L[ℝ] V}

variable {P : Line V →L[ℝ] U} {S : U →L[ℝ] E} {b : E →L[ℝ] Line V}
    {Z : Line V →L[ℝ] Line V}

theorem past_eq (h : Separates Z P)
    {x y : Line V} (hx : ∀ j ≤ (0:ℤ), Z x j = 0)
    (hy : ∀ j ≤ (0:ℤ), Z y j = 0) (he : P x = P y)
    (j : ℤ) (hj : j ≤ 0) : x j = y j := by
  refine sub_eq_zero.mp (h (x-y) ?_ (by rw [map_sub,he,sub_self]) j hj)
  intro i hi
  rw [map_sub,_root_.sub_apply,hx i hi,hy i hi,sub_self]

theorem past_start (h : Separates Z P) (hc : IsUnit (now P b S))
    (hb : ∀ x j, j ≤ (0:ℤ) → Z (b x) j = 0) (x : E) :
    ∀ j ≤ (0:ℤ), b x j = b (S (start P b S x)) j :=
  past_eq h (hb x) (hb _) (start_eq hc x).symm

theorem past_step (h : Separates Z P) (hp : IsUnit (previous P b S))
    (hd : ∀ w, Z (delay 1 w) = delay 1 (Z w))
    (hb : ∀ x j, j ≤ (0:ℤ) → Z (b x) j = 0) (z : U) (j : ℤ) (hj : j ≤ 0) :
    b (S z) j = b (S (transfer P b S z)) (j-1) := by
  have he := (transfer_eq hp z).symm
  have hv : ∀ i ≤ (0:ℤ), Z (delay 1 (b (S (transfer P b S z)))) i = 0 := by
    intro i hi
    rw [hd,delay_apply,hb _ _ (by omega)]
  simpa only [delay_apply,Nat.cast_one] using! past_eq h (hb _) hv he j hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
