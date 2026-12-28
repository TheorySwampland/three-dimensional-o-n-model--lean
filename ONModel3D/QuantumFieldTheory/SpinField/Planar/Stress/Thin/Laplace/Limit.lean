module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Positive

/-! # Second moments and exponential moments of the limiting pin field -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

open Critical Filter QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 1}
  {C ε M : ℝ} {x : Point 2} {f g : RealTest}

variable {s q : ℕ → ℕ}

theorem proxy_tendsto (h : Law.Control ν C) (hs : ∀ n, 1 ≤ s n)
    (hq : Tendsto q atTop atTop) (hf : TestBound f x ε M) (t : ℝ) :
    Tendsto (fun n => ∫ σ, (proxy ν (s n) (q n) f t σ -
      t * Law.reading ν (s n) (q n) f σ)^2 ∂ν.toMeasure) atTop (𝓝 0) := by
  have hq' : Tendsto (fun n => (q n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hq
  have he : Tendsto (fun n => C * (26 * 7^4 * ε^4 * (|t| * M)^2 / q n))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := 26 * 7^4 * ε^4 * (|t| * M)^2) |>.div_atTop hq').const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  filter_upwards [hf.large hq] with n hn using proxy_error h (hs n) hf hn.1 hn.2 t

theorem reading_bounded (h : Law.Control ν C) (hs : ∀ n, 1 ≤ s n) (q : ℕ → ℕ)
    (f : RealTest) (n : ℕ) : Bounded (Law.reading ν (s n) (q n) f) :=
  (h.bounds _ (hs n)).bounded_read _ _

theorem proxy_bounded (h : Law.Control ν C) (hs : ∀ n, 1 ≤ s n) (q : ℕ → ℕ)
    (f : RealTest) (t : ℝ) (n : ℕ) : Bounded (proxy ν (s n) (q n) f t) :=
  (h.bounds _ (hs n)).bounded_turned _ _ _

/-- Scalar weak convergence suffices. No fourth moment assumption is
made on the signed lattice readings. -/
theorem reading_sq_limit (h : Law.Control ν C) (hs : ∀ n, 1 ≤ s n)
    (hq : Tendsto q atTop atTop) (hf : HasCompactSupport ⇑f)
    (hw : Tendsto (fun n => ν.map (Law.reading ν (s n) (q n) f)) atTop
      (𝓝 (μ.map (fun ω => ω (componentTest 0 f))))) :
    Tendsto (fun n => ∫ σ, (Law.reading ν (s n) (q n) f σ)^2 ∂ν.toMeasure) atTop
      (𝓝 (∫ ω, (ω (componentTest 0 f))^2 ∂μ.toMeasure)) := by
  obtain ⟨ε, M, hb⟩ := testBound_of_compact hf
  have hx := reading_bounded h hs q f
  refine (sq_limit_parts (μ := μ) (ν := ν) (Z := fun ω : SpinField.Field 1 => ω (componentTest 0 f)) hx ?_).2
  intro t
  refine positive_sq_limit (C := Real.exp (rate C * ε^5 * (2*1*(|t| * M))^2))
    (fun n => (hx n).const_mul t) (proxy_bounded h hs q f t)
    (measurable_const.mul (Law.measurable_eval f)) (weak_scale hx (Law.measurable_eval f) hw t)
    (proxy_tendsto h hs hq hb t) ?_
  filter_upwards [hb.large hq] with n hn
  simpa only [one_mul] using proxy_exp h (hs n) hb hn.1 hn.2 t zero_le_one

/-- A uniform two-sided Laplace bound at the limit for a real test of
arbitrary sign and arbitrary real tilt. -/
theorem reading_exp_limit (h : Law.Control ν C) (hs : ∀ n, 1 ≤ s n)
    (hq : Tendsto q atTop atTop) (hf : TestBound f x ε M)
    (hw : Tendsto (fun n => ν.map (Law.reading ν (s n) (q n) f)) atTop
      (𝓝 (μ.map (fun ω => ω (componentTest 0 f))))) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * ω (componentTest 0 f))) μ.toMeasure ∧
      (∫ ω, Real.exp (t * ω (componentTest 0 f)) ∂μ.toMeasure) ≤
        Real.exp (4 * rate C * t^2 * (ε^5 * M^2)) := by
  have hx := reading_bounded h hs q f
  have hy := proxy_bounded h hs q f t
  have hz := measurable_const (a := t) |>.mul (Law.measurable_eval f)
  have hw' := weak_of_sq (fun n => (hx n).const_mul t) hy hz
    (weak_scale hx (Law.measurable_eval f) hw t) (proxy_tendsto h hs hq hf t)
  have he := weak_exp (C := Real.exp (rate C * ε^5 * (2*2*(|t| * M))^2))
    hy hz hw' (by
      filter_upwards [hf.large hq] with n hn using proxy_exp h (hs n) hf hn.1 hn.2 t zero_le_two)
  refine ⟨he.1, le_of_tendsto he.2 ?_⟩
  filter_upwards [hf.large hq] with n hn
  have hu := proxy_exp h (hs n) hf hn.1 hn.2 t zero_le_one
  simp only [one_mul, mul_one, mul_pow, sq_abs] at hu
  refine hu.trans_eq ?_
  congr 1
  ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
