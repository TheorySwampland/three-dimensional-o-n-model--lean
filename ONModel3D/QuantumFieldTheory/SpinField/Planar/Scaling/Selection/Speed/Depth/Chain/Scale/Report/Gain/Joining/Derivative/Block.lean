module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator

/-! Both laws see the same sum of translated columns on the radius R word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative

open Finset Filter MeasureTheory Reference Carrier
open Meet.Reading (Hilbert project positive)
open Meet.Restart
open Meet.Restart.Layer (translate difference difference_bound)
open Meet.Taylor (table loss loss_nonneg)
open Recovery.Letter (Word)
open Real (exp log)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {κ d D c C B ε : ℝ} {n R k : ℕ}

open Carrier.Balance (crop move_inside expand_crop)

variable {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}

def block (hr : 2*n ≤ R) (f : Word A n → ℝ) : Word A R → ℝ :=
  ∑ u : ↥(box n), f ∘ crop (move_inside u.property (by omega : n+n ≤ R))

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem block_bound (hr : 2*n ≤ R) {f : Word A n → ℝ}
    (hf : ∀ x, |f x| ≤ B) (x : Word A R) :
    |block hr f x| ≤ (box n).card*B := by
  rw [block,Finset.sum_apply]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun _ _ => hf _).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]

theorem block_expand (hh : Homogeneous p) (hr : 2*n ≤ R) (f : Word A n → ℝ) :
    (Hilbert.tests p).expand (box R) (block hr f) =
      blockSum hh n ((Hilbert.tests p).expand (box n) f) := by
  rw [block,← Meet.Correction.expand_apply,map_sum,blockSum_apply]
  exact sum_congr rfl fun u _ => by rw [Meet.Correction.expand_apply,expand_crop hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative
end
