module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Channel

/-! Predict under the incoming law, clip the prediction and center it under the target law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport

open Finset MeasureTheory Reference
open Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Tier (lo Slim)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {V W : Hilbert p} {n r k : ℕ} {Y d D B ε δ : ℝ}

def reading (hp : ∀ S x, 0 < entries p S x) (n : ℕ) (V : Hilbert p) (y : Word A n) :=
  (Hilbert.sample p hp).average (box n) y V

def column (q : Letters A) (hp : ∀ S x, 0 < entries p S x) (n : ℕ) (Y : ℝ)
    (V : Hilbert p) : Word A n → ℝ :=
  Spin.bounded q Y (reading hp n V)

theorem expand_reading (hp : ∀ S x, 0 < entries p S x) (n : ℕ) (V : Hilbert p) :
    (Hilbert.tests p).expand (box n) (reading hp n V) = lo hp n V :=
  ((Hilbert.sample p hp).localize_apply _ V).symm

theorem reading_mean (hp : ∀ S x, 0 < entries p S x) (n : ℕ) (V : Hilbert p) :
    Spin.wordMean p n (reading hp n V) = (Hilbert.sample p hp).law V := by
  rw [Spin.wordMean,← table_integral p hp]
  exact (Hilbert.sample p hp).total_average _ _

theorem reading_diff (hp : ∀ S x, 0 < entries p S x) (n : ℕ) (hk : 0 < k)
    (h : NormLE p k B (V-W)) :
    Moment (table p hp (box n)) k B (fun y => reading hp n V y - reading hp n W y) := by
  apply NormLE.word _ hk hp
  change NormLE p k B ((Hilbert.tests p).expand (box n) (reading hp n V - reading hp n W))
  rw [← (Hilbert.tests p).expand_sub,expand_reading,expand_reading,← map_sub]
  exact h.localize hp hk n

theorem column_bound (q : Letters A) (hp : ∀ S x, 0 < entries p S x) (n : ℕ)
    (hY : 0 ≤ Y) (V : Hilbert p) (y : Word A n) : |column q hp n Y V y| ≤ 2*Y :=
  Spin.bounded_bound hY _ _

theorem column_center (hq : ∀ S x, 0 < entries q S x) (hp : ∀ S x, 0 < entries p S x)
    (n : ℕ) (Y : ℝ) (V : Hilbert p) :
    (Hilbert.sample q hq).law ((Hilbert.tests q).expand (box n) (column q hp n Y V)) = 0 := by
  rw [← (Hilbert.sample q hq).total_average (box n)]
  simp_rw [(Hilbert.sample q hq).average_expand (show box n ⊆ box n from le_rfl)]
  have h := Spin.bounded_mean (p := q) Y (reading hp n V)
  rw [Spin.wordMean,← table_integral q hq] at h
  exact h

theorem column_shift (h : Near (table p hp (box n)) (table q hq (box n)) δ)
    (hY : 0 ≤ Y) (hδ : 0 ≤ δ) (V : Hilbert p) (k : ℕ) :
    Moment (table p hp (box n)) k (Y*δ)
      (fun y => column p hp n Y V y - column q hp n Y V y) := by
  have hc := h (f := fun y => Spin.cut Y (reading hp n V y)) hY (fun _ => Spin.cut_bound hY _)
  rw [table_integral,table_integral] at hc
  refine Moment.uniform _ _ (mul_nonneg hY hδ) fun y => ?_
  rw [column,column,Spin.bounded,Spin.bounded,sub_sub_sub_cancel_left,abs_sub_comm]
  exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end
