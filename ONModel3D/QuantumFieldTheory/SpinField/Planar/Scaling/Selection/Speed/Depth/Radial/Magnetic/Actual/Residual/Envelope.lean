module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Detector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the spatial price at every moment before specifying a
logarithmic interval or the small loss in the exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual

open Filter Finset Reference Meet
open Chain.Scale.Report (gap distance strong)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Real (exp log)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {a w : ℕ → ℝ} {m b k : ℕ} {K : Channel b A} {v : Letters A}
    {p q : ℕ → ℤ → Letters A} {D : Detector A X} {κ r L : ℝ}

theorem uniform (ha : PositiveScale l a) {u : ℕ → ℤ → ℝ}
    (h : Meet.Envelope l (fun s => L * window a s) a u) (hL : 0 < L) (hr : r < 1) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ L*window a s → u s i ≤ a s^r := by
  let e := (1-r)/2
  have he : 0 < e := half_pos (sub_pos.mpr hr)
  have hv : r < 1-e := by unfold e; linarith only [hr]
  have hd := div_pos he hL
  obtain ⟨C,hC,hb⟩ := h (e/L) hd
  filter_upwards [ha.pos,hb,absorb ha hv (C*exp e)] with s hs hb h₀ i hi
  have hu : e/L*i.natAbs ≤ e*window a s := by
    refine (mul_le_mul_of_nonneg_left hi hd.le).trans_eq ?_
    rw [← mul_assoc,div_mul_cancel₀ _ hL.ne']
  refine (hb i hi).trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu)
    (mul_pos hC hs).le).trans ?_)
  refine le_trans (le_of_eq ?_) h₀
  rw [window,Real.rpow_def_of_pos hs]
  conv_lhs => lhs; rhs; rw [← Real.exp_log hs]
  rw [mul_assoc,← Real.exp_add,mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem distances (h : Linked l w m K v κ D p q) (hk : 2 ≤ k) :
    ∃ t : ℕ, ∀ L > (0:ℝ), ∀ r < (1:ℝ), ∀ᶠ s in l, ∀ i : ℤ,
      (i.natAbs:ℝ) ≤ L*window (size D p q w m) s →
      Chain.Scale.Report.distance k t (p s i) (q s i) ≤ size D p q w m s^r := by
  obtain ⟨d,hd⟩ := h.moments
  exact ⟨d k,fun L hL r hr => uniform h.positive (hd k hk L hL) hL hr⟩

theorem detector (h : Linked l w m K v κ D p q) (hL : 0 < L) (hr : r < 1) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ L*window (size D p q w m) s →
      ‖gap D p q s i‖ ≤ size D p q w m s^r := by
  obtain ⟨t,ht⟩ := distances h (le_rfl : 2 ≤ 2)
  obtain ⟨C,hC,hb⟩ := Chain.Scale.Report.detector D t
  obtain ⟨u,hu,hu'⟩ := exists_between hr
  filter_upwards [ht L hL u hu',absorb h.positive hu C] with s hs hc i hi
  exact (hb _ _).trans ((mul_le_mul_of_nonneg_left (hs i hi) hC.le).trans hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual
end
