module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Compress
import Mathlib.Tactic.Positivity

/-! Price an arbitrary set of altered microscopic letters on the actual real trial. The exposed table already contains every factor off the displayed set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask

open Finset hiding expect
open Reference MeasureTheory
open Recovery.Letter (Word)
open Translation (Tilt Positive)
open Precision.Chart (exposed)
open Reflect.Readout (expect)
open Shield.Frontier.Letter.Physical.TreeLaw (full_pressure)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {V : Finset Site} {T : Tilt (Word A m)} {τ K δ : ℝ}

def factor (T : Tilt (Word A m)) (τ : ℝ) (V : Finset Site) (i : ↥V) (x : ↥V → Word A m) :=
  Precision.Chart.price T τ i.val (x i)

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem exposed_nonneg (hp : Positive T τ) (x : ↥V → Word A m) :
    0 ≤ exposed T τ V x := by
  apply integral_nonneg
  intro w
  unfold Precision.Chart.cell
  split
  · exact prod_nonneg fun i hi => (hp i (mem_sdiff.mp hi).1 _).2.le
  exact le_rfl

theorem full (hp : Positive T τ) (V : Finset Site) :
    read (factor T τ V) (exposed T τ V) univ = (T.partition τ).re := by
  rw [← full_pressure hp,Complex.ofReal_re]
  have he := Precision.Chart.expose (V := V) hp (fun _ => 1)
  simp only [mul_one] at he
  exact he.symm

theorem positive (hp : Positive T τ) : 0 < (T.partition τ).re :=
  by rw [← full_pressure hp,Complex.ofReal_re]; exact hp.partition _

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem deviation (h : T.Disk δ K) (ht : |τ| < δ) (i : ↥V) (x : ↥V → Word A m) :
    |factor T τ V i x - 1| ≤ K * |τ| := by
  have hz : (τ:ℂ) ∈ Metric.ball 0 δ := by simpa [Real.norm_eq_abs] using ht
  simp only [factor,Precision.Chart.price,Complex.add_re,Complex.one_re,add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans (by simpa using h.bound i.val (x i) _ hz)

variable {g : (↥V → Word A m) → ℝ} {B : ℝ}

theorem local_read (h : T.Disk δ K) (ht : |τ| < δ)
    (X : Finset (↥V)) (hB : 0 ≤ B) (hg : ∀ x, |g x| ≤ B) :
    |read (factor T τ V) (fun x => exposed T τ V x * g x) Xᶜ / (T.partition τ).re| ≤
      B * 2^X.card := by
  have hp := h.positive ht
  rw [abs_div,abs_of_pos (positive hp),div_le_iff₀ (positive hp)]
  have he := omit_bound (a := factor T τ V) (fun i x => (h.half ht i.val (x i)).1)
    (exposed_nonneg hp) (disjoint_compl_left (a := X)) hB hg
  rw [← full hp V]
  refine he.trans_eq (congrArg (fun Y => B * 2^X.card * read (factor T τ V) (exposed T τ V) Y) ?_)
  ext i
  by_cases hi : i ∈ X <;> simp [hi]

theorem mixed (h : T.Disk δ K) (ht : |τ| < δ)
    (X : Finset (↥V)) (hg : ∀ x, |g x| ≤ B) :
    |difference (factor T τ V) (exposed T τ V) g Xᶜ X / (T.partition τ).re| ≤
      B * (2 * (K*|τ|))^X.card := by
  have hp := h.positive ht
  rw [abs_div,abs_of_pos (positive hp),div_le_iff₀ (positive hp)]
  have he := difference_bound (a := factor T τ V) (fun i x => (h.half ht i.val (x i)).1)
    (exposed_nonneg hp) (mul_nonneg h.price (abs_nonneg _)) (deviation h ht)
    (disjoint_compl_left (a := X)) hg
  rw [← full hp V]
  refine he.trans_eq (congrArg (fun Y =>
    B * (2 * (K*|τ|))^X.card * read (factor T τ V) (exposed T τ V) Y) ?_)
  ext i
  by_cases hi : i ∈ X <;> simp [hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask
end
