module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Redraw.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Redraw.Local
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge the two diagonal costs and calibration at most once per
site to the respective local and full marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open Finset MeasureTheory Reference
open Stress.Fixed.Gap.Report (Test)
open Recovery.Letter (Word)
open Network.Eliminate.Origin.Point.Trim (clip)
open Reflect.Trial (excess excess_mean loss_nonneg loss_test clip_test)
open Real (exp log)
open scoped Classical


variable {A Ω : Type} [Nonempty A] [MeasurableSpace Ω] {r R n : ℕ} {M : ℝ}

namespace Redraw

open Reflect.Trial (payment payment_mono payment_add payment_scale payment_sum)

variable [Fintype A] {m u : ℕ} {B K C : ℝ} {v : Site} {q : Table A}
    {P : Site → Word A R → ℝ} {w : Redraw A Ω r n R M} {ξ : Word A R → Word A R → ℝ}

structure Costs (w : Redraw A Ω r n R M) (q : Table A) (v : Site) (P : Site → Word A R → ℝ)
    (m u : ℕ) (C : ℝ) : Prop where
  margin : r+2*m ≤ u
  localize : ∀ i ∈ box n, Restricted i m u (fun x z => w.fee P i (w.draw x z) x)
  left : ∀ i ∈ box n, ∑ x, q v R x * w.fee P i (w.draw x x) x ≤ C
  right : ∀ i ∈ box n, ∑ z, q v R z * w.fee P i (w.post z) z ≤ C
  diagonal : ∑ z, q v R z * w.calibration z ≤ C

theorem Costs.redrawn (h : w.Costs q v P m u C) (hq : ∀ i ∈ box n, Marginal q v i m R)
    (hB : 0 ≤ B) (he : Eligible q v m r n B ξ) :
    payment ξ (fun x z => w.total P (w.draw x z) x) ≤ (box n).card * (B*C) := by
  unfold total
  rw [payment_sum ξ (box n) (fun i x z => w.fee P i (w.draw x z) x)]
  refine (sum_le_card_nsmul _ _ (B*C) ?_).trans_eq (nsmul_eq_mul _ _)
  intro i hi
  exact (he.restricted (G := fun x z => w.fee P i (w.draw x z) x) hi (hq i hi) h.margin (fun x => w.fee_nonneg P i (w.draw x x) x)
    (h.localize i hi)).trans (mul_le_mul_of_nonneg_left (h.left i hi) hB)

theorem Costs.original (h : w.Costs q v P m u C)
    (hB : 0 ≤ B) (he : Eligible q v m r n B ξ) :
    payment ξ (fun _ z => w.total P (w.post z) z) ≤ (box n).card * (B*C) := by
  unfold total
  rw [payment_sum ξ (box n) (fun i _ z => w.fee P i (w.post z) z)]
  refine (sum_le_card_nsmul _ _ (B*C) ?_).trans_eq (nsmul_eq_mul _ _)
  intro i hi
  exact (he.right (fun z => w.fee_nonneg P i (w.post z) z)).trans
    (mul_le_mul_of_nonneg_left (h.right i hi) hB)

def price (n : ℕ) (K C : ℝ) := 8*K^2*(2*((box n).card:ℝ)+1)*C

theorem Costs.pay (h : w.Costs q v P m u C) (hq : ∀ i ∈ box n, Marginal q v i m R)
    (hw : w.Exact (q v R)) (hp : ∀ y, 0 < q v R y) (hm : 1 ≤ size n M)
    (hK : 2*size n M ≤ K) (hl : ∀ x z, 2*size n M - log (q v R x / q v R z) ≤ K)
    (hB : 0 ≤ B) (he : Eligible q v m r n B ξ) :
    payment ξ (fun x z => max 0 ((∑ i ∈ box n, P i x) - (∑ i ∈ box n, P i z) -
      log (q v R x / q v R z))) ≤ B*price n K C := by
  refine (payment_mono he.1 (fun x z hx => hw.pair hp hm hK (he.2.1 x z hx) (hl x z) P)).trans ?_
  rw [payment_scale,payment_add,payment_add]
  have hc := (he.right w.calibration_nonneg).trans (mul_le_mul_of_nonneg_left h.diagonal hB)
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (h.redrawn hq hB he) (add_le_add (h.original hB he) hc)) (by positivity :
      0 ≤ 8*K^2)).trans_eq ?_
  unfold price
  ring

end Redraw
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
