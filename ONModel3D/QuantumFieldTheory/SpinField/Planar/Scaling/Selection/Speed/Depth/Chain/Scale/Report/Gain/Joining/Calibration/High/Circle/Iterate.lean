module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Step

/-! The identification holds on the entire past and for all arm
lengths at once. There is no choice of an error threshold at each
new length. -/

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

theorem past_power (h : Separates Z P)
    (hc : IsUnit (now P b S)) (hp : IsUnit (previous P b S))
    (hd : ∀ w, Z (delay 1 w) = delay 1 (Z w))
    (hb : ∀ x j, j ≤ (0:ℤ) → Z (b x) j = 0) (x : E) (n : ℕ) (j : ℤ) (hj : j ≤ 0) :
    b x j = b (S ((transfer P b S ^ n) (start P b S x))) (j-n) := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.cast_zero,sub_zero]
    exact past_start h hc hb x j hj
  | succ n ih =>
    rw [ih,Nat.cast_succ,← sub_sub,pow_succ']
    exact past_step h hp hd hb _ _ (by omega)

theorem past_difference (h : Separates Z P)
    (hc : IsUnit (now P b S)) (hp : IsUnit (previous P b S))
    (hd : ∀ w, Z (delay 1 w) = delay 1 (Z w))
    (hb : ∀ x j, j ≤ (0:ℤ) → Z (b x) j = 0) (x : E) (n : ℕ) :
    ∀ j ≤ (0:ℤ), (b x - delay n (b (S ((transfer P b S ^ n) (start P b S x))))) j = 0 := by
  intro j hj
  rw [_root_.sub_apply,delay_apply,sub_eq_zero]
  exact past_power h hc hp hd hb x n j hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
