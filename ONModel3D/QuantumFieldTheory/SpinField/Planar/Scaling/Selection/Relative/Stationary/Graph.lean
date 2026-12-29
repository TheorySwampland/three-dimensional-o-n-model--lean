module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Stationary.Trial

/-! Recognize the output of an ordinary contracting graph through
finite, tilted measurements. The signed candidate needs only to
belong to its image. The starting state of the unknown limiting
probability does not enter the finite tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Stationary

open Filter Reference MeasureTheory
open scoped Topology NNReal

variable {Ω : ℕ → Type*} [∀ n, TopologicalSpace (Ω n)] [∀ n, MeasurableSpace (Ω n)]
    [∀ n, CompactSpace (Ω n)] [∀ n, OpensMeasurableSpace (Ω n)]
    {T : ∀ n, Tilt (Ω n)} {p : Seminorm ℝ (SpinTest 2)} {M : SpinTest 2 → ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b : ℕ} {K : Channel b A} {U : Reader A} {P : Table A}

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem graph_fixed {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
    {F : Y → Y} {c : ℝ≥0} (hf : ContractingWith c F) {R : Y → Table A}
    (hr : ContinuousAt R (ContractingWith.fixedPoint F hf))
    (he : ∀ y, K.advance (R y) = R (F y)) (hv : P ∈ Set.range R)
    (hp : K.advance P = P) : R (ContractingWith.fixedPoint F hf) = P := by
  obtain ⟨v,hv⟩ := hv
  have hu (k : ℕ) : R (F^[k] v) = P := by
    induction k with
    | zero => exact hv
    | succ k ih => rw [Function.iterate_succ_apply',← he,ih,hp]
  exact tendsto_nhds_unique (hr.tendsto.comp (hf.tendsto_iterate_fixedPoint v))
    (tendsto_const_nhds.congr fun k => (hu k).symm)

theorem recover (h : Tilt.Calibration T p M) (hr : Meet.Restart.Regular U)
    {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
    {F : Y → Y} {c : ℝ≥0} (hf : ContractingWith c F) (R : Y → Table A)
    (hc : ContinuousAt R (ContractingWith.fixedPoint F hf))
    (he : ∀ y, K.advance (R y) = R (F y)) (hv : P ∈ Set.range R)
    (hs : ∃ (k : ℕ) (y : Y), ∀ s a,
      Tendsto (fun n => K.advance^[k] (U.initial (T n).law) s a) atTop (𝓝 (R y s a)))
    (hp : K.advance P = P) : Recovers K U (line M) P := by
  have h₀ := graph_fixed hf hc he hv hp
  rw [← h₀]
  apply Recovers.of_contraction hf hf.fixedPoint_isFixedPt R hc he
  intro μ hm
  obtain ⟨k,y,hy⟩ := hs
  exact ⟨k,y,funext fun s => funext fun a =>
    tendsto_nhds_unique (trial_read K h hm hr k s a) (hy s a)⟩

theorem recover_of_close (h : Tilt.Calibration T p M) (hr : Meet.Restart.Regular U)
    (hp : K.advance P = P)
    (hc : ∀ s a, ∀ ε > (0:ℝ), ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      dist (K.advance^[k] (U.initial (T n).law) s a) (K.advance^[k] P s a) ≤ ε) :
    Recovers K U (line M) P := by
  intro μ hm s a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he (k : ℕ) : K.advance^[k] P = P := Function.IsFixedPt.iterate hp k
  filter_upwards [hc s a _ (half_pos hε)] with k hk
  rw [he k] at hk
  exact (le_of_tendsto ((trial_read K h hm hr k s a).dist tendsto_const_nhds) hk).trans_lt
    (half_lt_self hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Stationary
