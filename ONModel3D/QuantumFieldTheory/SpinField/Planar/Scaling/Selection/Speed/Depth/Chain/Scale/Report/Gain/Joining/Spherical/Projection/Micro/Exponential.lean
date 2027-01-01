module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure

/-! An exponentially weighted change of variables analytic in operator norm.
Both the operator and the bounded test implementing its transpose are constructed
by absolutely convergent series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro

open Letter.Period.Magnetic Network Filter Real
open scoped Topology

variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]

private theorem bounded_series {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b : ℕ → E) (hb : ∀ n, ‖b n‖ ≤ 1) {t : ℝ} (ht : |t| < 1) :
    Summable fun n : ℕ => t^n • b n := by
  refine .of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg _) ht) fun n => ?_
  rw [norm_smul,Real.norm_eq_abs,abs_pow]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (hb n)

theorem exponential {f : Ω → Λ} {a l : Ω → ℝ}
    (hf : Measurable f) (ha : Measurable a) (hl : Measurable l) (h₀ : ∀ x, 0 ≤ l x)
    (hb : ∀ x, |a x| * exp (l x) ≤ 1) (Δ : ℝ) :
    ∃ Y : ℝ → N Ω →L[ℝ] N Λ, AnalyticAt ℝ Y Δ ∧ ∀ δ : ℝ, |δ-Δ| < 1 →
      ∀ R : Table.Map Λ, ∃ P : Table.Map Ω,
        (∀ y, N.eval _ (Y δ y) R = N.eval _ y P) ∧
        ∀ x, P x = a x * exp ((δ-Δ)*l x) * R (f x) := by
  have hc (n : ℕ) (x : Ω) : |Initial.coefficient a l n x| ≤ 1 := by
    have h := Initial.coeff_le (a := a) h₀ x n zero_le_one
    rw [one_pow,one_mul,one_mul] at h
    exact h.trans (hb x)
  let b := fun n => N.push f _ hf (Initial.measurable_coefficient ha hl n) zero_le_one (hc n)
  let c := fun n => N.pull f _ hf (Initial.measurable_coefficient ha hl n) zero_le_one (hc n)
  have hs {t : ℝ} (ht : |t| < 1) :=
    bounded_series b (fun n => N.norm_push_le _ _ _ _ _ _) ht
  refine ⟨fun d => ∑' n, (d-Δ)^n • b n,?_,?_⟩
  · let p : FormalMultilinearSeries ℝ ℝ (N Ω →L[ℝ] N Λ) :=
      fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (b n)
    refine ⟨p,hasFPowerSeriesAt_iff'.mpr ?_⟩
    filter_upwards [Metric.ball_mem_nhds Δ one_pos] with d hd
    have ht : |d-Δ| < 1 := by simpa only [Real.dist_eq] using Metric.mem_ball.mp hd
    have he (n) : p.coeff n = b n := by simp [p,FormalMultilinearSeries.coeff]
    simp only [he]
    exact (hs ht).hasSum
  intro δ hd R
  have hr := (ContinuousLinearMap.apply ℝ (Table.Map Ω) R).hasSum
    (bounded_series c (fun n => N.norm_pull_le _ _ _ _ _ _) hd).hasSum
  refine ⟨(∑' n, (δ-Δ)^n • c n) R,?_,?_⟩
  · intro y
    have hy := (N.eval Ω y).hasSum hr
    have hz := (ContinuousLinearMap.apply ℝ ℝ R).hasSum ((N.eval Λ).hasSum
      ((ContinuousLinearMap.apply ℝ (N Λ) y).hasSum (hs hd).hasSum))
    exact hz.unique (hy.congr_fun fun n => by
      simp only [ContinuousLinearMap.apply_apply,map_smul,b,c,N.eval_push])
  intro x
  refine ((Table.eval x).hasSum hr).unique ?_
  refine ((Initial.series a l x (δ-Δ)).mul_right (R (f x))).congr_fun fun n => ?_
  simp only [ContinuousLinearMap.apply_apply,map_smul,smul_eq_mul,mul_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end
