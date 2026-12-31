module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Truncate
import Mathlib.Tactic.Positivity

/-! Compare the actual prediction with the projection of the clipped target column. -/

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

variable {R : ℕ} {f : Word A n → ℝ}

theorem Near.predict (h : Near (table p hp (box R)) (table q hq (box R)) (ε^k))
    (hk : 0 < k) (he : 0 ≤ ε) (hB : 0 ≤ B) (hf : ∀ y, |f y| ≤ B)
    (hn : n ≤ R) (hr : r ≤ R)
    (hv : NormLE p k D (V - (Hilbert.tests p).expand (box n) f)) :
    Moment (table p hp (box r)) k (2*(D+2*B*ε))
      (fun y => reading hp r V y - reading hq r ((Hilbert.tests q).expand (box n) f) y) := by
  simpa only [sub_add_sub_cancel] using
    (reading_diff hp r hk hv).add (h.read hk he hB hf hn hr) hk

theorem Near.column_prediction
    (h : Near (table p hp (box R)) (table q hq (box R)) (ε^k))
    (hk : 2 ≤ k) (he : 0 ≤ ε) (hd : 0 < d) (hY : 0 < Y)
    (hn : n ≤ R) (hr : r ≤ R) (hv : Slim hp (2*k) d D V)
    (hzero : (Hilbert.sample p hp).law V = 0) :
    Moment (table p hp (box r)) k (2*(truncation D d Y (ε^k) n+2*(2*Y)*ε))
      (fun y => reading hp r V y -
        reading hq r ((Hilbert.tests q).expand (box n) (column q hp n Y V)) y) :=
  h.predict (by omega) he (by positivity) (column_bound q hp n hY.le V) hn hr
    (truncation_bound hk hd hY (pow_nonneg he _)
      (h.image (table_image hp hn) (table_image hq hn)) hv hzero)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end
