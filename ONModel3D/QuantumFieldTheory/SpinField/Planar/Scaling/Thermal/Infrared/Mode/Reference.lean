module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Limit

/-! Extract the nonzero bounded magnetic coordinate at all dyadic radii.
The truncation height is chosen once, from the true fourth moment and
the signed leading coefficient of this limiting law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode

open Critical.Interaction Filter MeasureTheory
open scoped Topology

variable {P Q : FieldLaw 2} {G : ℝ → ℝ} {L : ℕ → Row} {H A : Dipole}
  {S : ℕ → ℝ} {η Δ e α a D B N T J δ x : ℝ} {k : ℕ} {R : Row}

theorem power_add (e : ℝ) (k m : ℕ) :
    power e (k+m) = power e k * power e m := by
  rw [power, pow_add, Real.mul_rpow (by positivity) (by positivity)]
  rfl

private theorem next (e d : ℝ) (k : ℕ) :
    (2:ℝ)^(-e) * (power e (k+1) * d) = power e k * d := by
  rw [power_add, show power e 1 = 2^e by simp [power], Real.rpow_neg (by positivity)]
  have hp : (2:ℝ)^e ≠ 0 := by positivity
  field_simp

private theorem scale (h : Square R G H A B x k δ)
    (hb : power e k ^ 2 * (B * covariance R.field G H A x (2^(k+k)*x) + δ) ≤ N^2)
    (hn : 0 < N) (ht : 0 < T) (ha : 0 < a) (hj : 0 < J)
    (hm : (∫ σ, (R.test G A (2^k*x) σ)^4 ∂R.state.toMeasure) ≤ J)
    (hc : N^2 * (J/T^2) ≤ (a/4)^2) :
    (∀ Y : Observable, angle R (2^k*x) Y → |power e k * entry R G H x Y| ≤ N) ∧
      |power e k * entry R G H x (tail R G A (2^k*x) T)| ≤ a/4 := by
  constructor
  · intro Y hy
    apply le_of_sq_le_sq _ hn.le
    rw [sq_abs, mul_pow]
    exact (mul_le_mul_of_nonneg_left (h.angle hy) (sq_nonneg _)).trans hb
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow]
    refine (mul_le_mul_of_nonneg_left (h.tail_le ht hm) (sq_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans hc

private theorem cutoff (hn : 0 < N) (hj : 0 < J) (ha : 0 < a) :
    ∃ T > (0 : ℝ), N^2 * (J/T^2) ≤ (a/4)^2 := by
  refine ⟨N*Real.sqrt J/(a/4),by positivity,?_⟩
  rw [div_pow, mul_pow, Real.sq_sqrt hj.le]
  exact le_of_eq (by field_simp)

theorem references (ho : Reheat.Orbit P G η) (hS : Tendsto S atTop atTop)
    (hq : HasFieldLimit atTop (zoom P G ∘ S) Q) (hΔ : Scales Q Δ)
    (hl : HasFieldLimit atTop (fun i => (L i).field) P) (h : Radial Q H A Δ e α a 1 D)
    (hα : 0 < α) (ha : 0 < a) (hB : 0 ≤ B) (hr : Reflection L G H A B) :
    ∃ N > (0:ℝ), ∃ T > (0:ℝ), ∀ j : ℕ, ∀ ε > (0:ℝ), ∀ᶠ k in atTop,
      ∀ᶠ i in atTop, ∀ᶠ n in atTop,
        Reference (L n) G H A e a N T (radius (j+k) (S i)) k ε := by
  obtain ⟨J,hJ,hj⟩ := fourth_upper hl ho A
  let N := Real.sqrt (B*a+2)
  have hN : 0 < N := by unfold N; positivity
  have hN' : N^2 = B*a+2 := Real.sq_sqrt (by positivity)
  obtain ⟨T,hT,hc⟩ := cutoff hN hJ ha
  refine ⟨N,hN,T,hT,fun j ε hε => ?_⟩
  let δ (k : ℕ) := (power e k ^ 2)⁻¹
  let y (p : Stage) := radius (j+p.1) (S p.2.1)
  have hu : ∀ᶠ p in stages, Square (L p.2.2) G H A B (y p) p.1 (δ p.1) :=
    stages_iff.mpr (Eventually.of_forall fun k =>
      (radius_large hS (j+k)).eventually (hr k _ (inv_pos.mpr (sq_pos_of_pos (power_pos e k)))))
  have hv : ∀ᶠ p in stages, (∫ σ, ((L p.2.2).test G A (2^p.1*y p) σ)^4
      ∂(L p.2.2).state.toMeasure) ≤ J := by
    refine stages_iff.mpr (Eventually.of_forall fun k => ?_)
    filter_upwards [(radius_large hS (j+k)).eventually_gt_atTop 0] with i hi
    exact hj (2^k*radius (j+k) (S i)) (mul_pos (pow_pos (zero_lt_two : (0:ℝ) < 2) k) hi)
  have hf := sample_limit ho hS hq hΔ hl h hα j tendsto_id
  have hg := (sample_limit ho hS hq hΔ hl h hα j
    (show Tendsto (fun k : ℕ => k+1) atTop atTop from
      tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id)).const_mul ((2:ℝ)^(-e))
  have hh := (sample_limit ho hS hq hΔ hl h hα j
    (show Tendsto (fun k : ℕ => k+k) atTop atTop from
      tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) tendsto_id)).const_mul B
  refine (stages_iff (f := fun p => Reference (L p.2.2) G H A e a N T (y p) p.1 ε)).mp ?_
  filter_upwards [hu,hv,Metric.tendsto_nhds.mp hf _ hε,Metric.tendsto_nhds.mp hg _ hε,
    hh.eventually_le_const (lt_add_one _)] with p hp hm h₁ h₂ h₃
  simp only [Real.dist_eq, sample, id_eq] at h₁ h₂
  rw [next, pow_succ' (2:ℝ), mul_assoc] at h₂
  have hb : power e p.1 ^ 2 *
      (B * covariance (L p.2.2).field G H A (y p) (2^(p.1+p.1)*y p) + δ p.1) ≤ N^2 := by
    simp only [sample] at h₃
    rw [power_add, ← sq] at h₃
    rw [mul_add, show power e p.1 ^ 2 * δ p.1 = 1 from
      mul_inv_cancel₀ (sq_pos_of_pos (power_pos e p.1)).ne', mul_left_comm, hN']
    exact (add_le_add h₃ (le_refl 1)).trans_eq (by ring)
  have h₄ := scale hp hb hN hT ha hJ hm hc
  exact ⟨h₁.le,h₂.le,h₄.1,h₄.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode
end
