module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series.Pair
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range.Record
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Comparison

/-! Transfer from a genuine superlinear power bound at the end of
each row to dense records of smaller slope. The physical mass history
is used two dyadic steps above each selected radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series

open Filter NonGaussian NonGaussian.Budget

variable {D α δ A p : ℝ} {n : ℕ → ℕ} {b : ℕ → Band} {β : Band} {i k : ℕ}

theorem record_regular (hp : 0 ≤ p) (hi : IsRecord (dyadicLog (X β)) p i) (k : ℕ) :
    Charge.Regular (X β) p ((2:ℝ)^(p*k+p)) (2^(i+k)) := by
  have hb := in_band β.property
  have hm := dyadicLog_mono (Length.positive hb) (Length.mono hb)
  apply Qualification.regular_of_log (Length.positive hb) (Length.mono hb) hp
  intro j hj
  have hl := hm hj
  rw [Nat.cast_add]
  rcases le_total j i with h|h
  · linarith only [hi j h,hm (Nat.le_add_right i k)]
  · linarith only [hl,mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr h) hp]

theorem base (hp : 0 ≤ p) (hi : IsRecord (dyadicLog (X β)) p i) :
    Charge.Regular (X β) p ((2:ℝ)^p) (2^i) := by
  simpa using record_regular hp hi 0

theorem root_history (hα : 0 < α) (hn : ∀ s, budget s ≤ n s)
    (hm : ∀ s, (2:ℝ)^(n s) * m (b s) ≤ D) :
    History (schedule hn hm) (roots n (sample b) (1+α)) α ((2:ℝ)^((1+α)*2+(1+α))) := by
  refine Eventually.of_forall fun k hk => ?_
  change Charge.Regular (X (b (Nat.log 8 k))) _ _ (2^radius n k)
  rw [(at_middle hn hk.1 (Nat.zero_le _)).1]
  simpa only [Nat.cast_ofNat] using record_regular (β := b (Nat.log 8 k))
    (p := 1+α) (i := start (n (Nat.log 8 k)) (Nat.log 8 k) + k) (by positivity) hk.2 2

theorem root_density (hα : 0 < α) (hδ : α < δ) (hA : 0 < A)
    (hn : ∀ s, budget s ≤ n s)
    (hr : ∀ s, Charge.Regular (X (b s)) (1+δ) A (2^(n s))) :
    IntegerCharge.Growth.Return.Dense (roots n (sample b) (1+α)) := by
  refine dense (sub_pos.mpr hδ) (by positivity)
    (fun s => dyadic_upper (in_band (b s).property)) hn (M := Real.logb 2 A) ?_
  intro s i hi
  have hu := Long.Range.regular_log (ρ := -(1+δ))
    (Length.positive (in_band (b s).property)) hA (by rw [neg_neg]; exact hr s) hi
  unfold sample
  linarith only [hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series
