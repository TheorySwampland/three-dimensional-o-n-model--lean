module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Mix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Restriction

/-! Pull a conditional determinant back to the complete history
only after applying the exchange on the two visible sides. Its
moment is paid on the original initial window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross

open Recovery.Layer.Band.Tree (combine extract extra glue extract_glue extra_glue glue_extract
  outer group)
open Recovery.Letter (Word)
open Meet.Separation (Outside transition)
open UniqueCFT.Report (Law)
open Critical Finset
open scoped Classical

variable {A H : Type} [Fintype A] [Fintype H] {p n N : ℕ}

open Recovery.Layer.Band (observed)
open Recovery.Layer.Band.Tree (word pair root word_measurable)
open Meet.Separation (origin history remote measurable_history measurable_remote)
open MeasureTheory ProbabilityTheory
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    {r k : ℕ} (K : Site → Word H r → Law A) (q : Measure (Site → H))

open Magnetic.Word.Ring (Panel distribution panel_sum split_transition)
open Meet.Separation (Outside)
variable {L : ℕ}

open WordJet (Direction testNorm)
open WordJet.Shield (mix)
open PowerSeries

variable [IsProbabilityMeasure q]

set_option maxHeartbeats 650000 in
theorem single (hp : p ≤ n) (hn : n ≤ L) (hL : L ≤ N)
    {m G : Full A H r L N → ℝ} {F : Full A H r L N → Direction}
    {T δ B : ℝ} (hs : mix univ (reduced K q p hn hL) label exchange δ)
    (hm : ∀ x, |m x| ≤ 1) (hg : ∀ x, |G x| ≤ 1)
    (hi : Inner p m) (ho : Outer n G) (hf : Divides p n F)
    (ht : 0 < T) (k : ℕ)
    (hw : ∑ x, actual K q hL x * testNorm k 1 (F x)^4 ≤ B) :
    |coeff k (determinant (actual K q hL) Prod.fst F m G)| ≤ T*δ + 2*(2*B)/T := by
  have hr (x) : 0 ≤ reduced K q p hn hL x :=
    mul_nonneg measureReal_nonneg ((later K hn hL x.1.1 x.1.2.2).positive x.2).le
  exact compress (panel_push K q hp hn hL) (Ring.divide A hn) (trim_label hp hn hL)
    hr hs hm hg (hi.reads hp hn hL) (ho.reads hp hn hL) (hf.factors hp hn hL) ht hw

omit [IsProbabilityMeasure q] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSingletonClass H] in
theorem weighted_sum (hL : L ≤ N) (f : Word H (combine N r) → ℝ) :
    ∑ x, actual K q hL x * f (raw x) =
      ∑ w, q.real {u | Recovery.Layer.Band.window (box (combine N r)) u = w} * f w := by
  rw [Fintype.sum_prod_type,sum_comm,← Equiv.sum_comp (group H N r).symm]
  refine sum_congr rfl fun w _ => ?_
  change ∑ y : Word A L, (origin q w * (transition K (extract hL w)).mass y) *
    f ((group H N r).symm w) = _
  rw [← sum_mul,← mul_sum,Law.total,mul_one]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross
end
