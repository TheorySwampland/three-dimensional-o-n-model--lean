module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Shift

/-! # From the reflected two-point profile to the propagation limit

The growth estimate follows from the peak envelope at a fixed shift.
The comparison with a displaced time uses a strictly larger fixed
height to absorb the rounding error and the moving endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete (Raw signal signal_nonneg)
open Speed (exponential error)
open Set MeasureTheory Real Curvature
open scoped Topology

variable {V : ℝ → Raw} {t₀ α κ ξ β γ ν ν₀ K C : ℝ} {T : Template (signal V)}
  {μ : ProbabilityMeasure (SpinConfiguration 2)}
  {f : ℝ → ℝ} {Z : Type*} [TopologicalSpace Z] {Y : ℝ → Z} {F : Set Z}

private theorem profile_cap (hc : 0 < C) (hν : 0 < ν) (hν₁ : ν ≤ 1)
    (h : ∀ u : ℝ, f (u + log 16) ≤ C * exp (-(4*u)) * (2 * exp (ν * |u|) + 1)) :
    ∃ A : ℝ, ∀ z : ℝ, f z ≤ A * exp (-(4 * z) + ν * |z|) := by
  refine ⟨C * 3 * exp (5 * log 16),?_⟩
  intro z
  let u := z - log 16
  have h₁ : 1 ≤ exp (ν * |u|) := one_le_exp_iff.mpr (mul_nonneg hν.le (abs_nonneg _))
  have hl : 0 ≤ log 16 := log_nonneg (by norm_num)
  have h₂ : |u| ≤ |z| + log 16 := (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hl])
  have h₃ : ν * |u| ≤ ν * |z| + log 16 := by
    linarith only [mul_le_mul_of_nonneg_left h₂ hν.le, mul_le_of_le_one_left hl hν₁]
  have hh := h u
  rw [show u + log 16 = z from sub_add_cancel ..] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left
    (show 2 * exp (ν * |u|) + 1 ≤ 3 * exp (ν * |u|) by linarith only [h₁])
    (by positivity : 0 ≤ C * exp (-(4*u)))).trans ?_)
  rw [mul_mul_mul_comm, mul_assoc (C*3), ← exp_add, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by unfold u at *; linarith only [h₃])) (by positivity)

/-- Only the spectral form of the actual normalized two-point limits is
needed. Initial mass, growth, and comparison with the shifted prediction
are conclusions on a true table. Each height is fixed before taking the
limit. The extraction uses only the peak times. -/
theorem Table.propagation (h : Table V T α κ ξ t₀ K)
    (hμ : IsFreeBoundaryState betaChi μ) (hc : Current.BoundedTwist)
    (hβ : 0 < β) (hβξ : β < ξ)
    (hp : ∀ ν ∈ Ioc 0 ν₀, ν ≤ 1 →
      ∀ s : ℕ → ℝ, Tendsto s atTop atTop →
        (∀ i, exponential (signal V) t₀ ν (s i) ≤ 2 * signal V (s i)) →
        (∀ i, error β (s i) ≤ signal V (s i)) →
        ∀ P ∈ F, Tendsto (Y ∘ s) atTop (𝓝 P) →
        ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ (ρ : Measure ℝ) (f : ℝ → ℝ), IsFiniteMeasure ρ ∧
          (∀ z : ℝ, Integrable (fun D => exp (-(2 * z) * D)) ρ ∧
            (∫ D, exp (-(2 * z) * D) ∂ρ) = f z ^ 2) ∧
          ∀ z : ℝ, Tendsto (fun i =>
            Shell.mirror μ (T.X (s (k i))) (terminal (s (k i) + z)) / signal V (s (k i)))
            atTop (𝓝 (f z))) :
    Nonempty (Propagation Y F (signal V) t₀ β ν₀) := by
  obtain ⟨c,hc',hpeak⟩ := h.peak_unit hμ hc hβ hβξ
  obtain ⟨C,hC,hshift⟩ := h.shift hμ hc
  have hd : 0 < log 16 := log_pos (by norm_num)
  refine ⟨⟨log 16 + 1,c,C,by positivity,hc',hC,?_⟩⟩
  intro ν hν hν' s t hs hh he ht P hP hY u v hu hv
  obtain ⟨k,hk,ρ,f,hρ,hσ,hf⟩ := hp ν hν hν' s hs hh he P hP hY
  have hs' : Tendsto (fun i => s (k i)) atTop atTop := hs.comp hk.tendsto_atTop
  have hpos (i : ℕ) : 0 < signal V (s i) := (Speed.error_pos _ _).trans_le (he i)
  have hb (z : ℝ) : 0 ≤ f z :=
    ge_of_tendsto (hf z) (Eventually.of_forall fun i =>
      div_nonneg (Shell.mirror_nonneg ..) (hpos _).le)
  have h₀ : c ≤ f 0 := by
    apply ge_of_tendsto (hf 0)
    filter_upwards [hs'.eventually hpeak] with i hi
    rw [add_zero]
    exact hi ν hν.1 hν' (hh _) (he _)
  have hcap := profile_cap (f := f) hC hν.1 hν' (fun y => by
    apply le_of_tendsto (hf (y + log 16))
    filter_upwards [hs'.eventually (hshift |y| β hβ hβξ),
      hs'.eventually_ge_atTop (t₀-y)] with i hi ht₀
    let a := s (k i)
    have hw := hi (a+y) (by unfold a; rw [add_sub_cancel_left]) _ le_rfl
    rw [add_assoc,show a+y-s (k i) = y from add_sub_cancel_left _ _] at hw
    have hl := (Speed.le_exponential hν.1.le (b := signal V)
      (fun _ _ => signal_nonneg ..) h.cap a (show t₀ ≤ a+y by unfold a; linarith only [ht₀])).trans (hh (k i))
    rw [show a+y-s (k i) = y from add_sub_cancel_left _ _] at hl
    have hl' : signal V (a+y) ≤ 2 * exp (ν * |y|) * signal V a := by
      rw [neg_mul,exp_neg,← div_eq_inv_mul,div_le_iff₀ (exp_pos _)] at hl
      exact hl.trans_eq (by unfold a; ring)
    apply (div_le_iff₀ (hpos _)).mpr
    exact hw.trans ((mul_le_mul_of_nonneg_left (add_le_add hl' (he _)) (by positivity :
      0 ≤ C * exp (-(4*y)))).trans_eq (by unfold a; ring)))
  let S : Radial ν := ⟨ρ,f,hρ,hb,fun z => (hσ z).1,fun z => (hσ z).2,hcap⟩
  refine ⟨ρ,hρ,?_,S.growth,?_⟩
  · rw [show ρ.real univ = f 0 ^ 2 from S.initial]
    exact pow_le_pow_left₀ hc'.le h₀ _
  let γ := (β + ξ) / 2
  have hγ : β < γ := by unfold γ; linarith
  have hγ' : γ < ξ := by unfold γ; linarith
  have hf' := error_fraction hs hβ he hγ
  have hh' := (((hu.const_mul 4).neg.rexp.const_mul C).mul (hv.add hf'))
  rw [add_zero] at hh'
  have hm : f (u+(log 16+1)) ≤ C * exp (-(4*u)) * v := by
    refine le_of_tendsto_of_tendsto (hf _) (hh'.comp hk.tendsto_atTop) ?_
    filter_upwards [hs'.eventually (hshift _ γ (hβ.trans hγ) hγ'),
        (hu.comp hk.tendsto_atTop).eventually_lt_const (by linarith : u < u + 1)]
        with i hi hu'
    simp only [Function.comp_apply] at hu'
    have hh := hi _ (ht (k i)) (s (k i) + (u + (log 16 + 1))) (by linarith)
    simp only [Function.comp_apply]
    rw [← add_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hh (hpos _).le
  rw [show propagated ρ (log 16 + 1) u = (exp (4*u) * f (u+(log 16+1)))^2 from S.shifted ..]
  apply pow_le_pow_left₀ (mul_nonneg (exp_pos _).le (hb _))
  refine (mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, mul_left_comm (exp _) C,← exp_add,add_neg_cancel,exp_zero,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
