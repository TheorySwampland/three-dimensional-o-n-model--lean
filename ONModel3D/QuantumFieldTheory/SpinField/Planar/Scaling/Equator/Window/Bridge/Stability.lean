module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Fresh

/-! Uniform convergence of finite-window likelihood ratios
implies convergence of the variational entropy. Only the positive
part of a centered test needs a uniform expectation bound. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open Filter MeasureTheory
open Window.Ramp (Label)
open Window.Ramp.White (base same Sample law)
open Window.Ramp.Dual (Uses Test values cost)
open scoped Topology
namespace Stability
variable {A : Finset Label} {P Q : Measure Sample} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {δ : ℝ}

/-- Compare positive tests with a relative error independent of the
size of the test. -/
def Near (A : Finset Label) (Q P : Measure Sample) (δ : ℝ) : Prop :=
  ∀ u : Test Sample, Uses same A u.f → (∀ p, 0 ≤ u.f p) →
    (1-δ) * (∫ p, u.f p ∂P) ≤ (∫ p, u.f p ∂Q) ∧
    (∫ p, u.f p ∂Q) ≤ (1+δ) * (∫ p, u.f p ∂P)

def upper (u : Test Sample) : Test Sample where
  f p := max (u.f p - u.logMean base) 0
  meas := (u.meas.sub_const _).max measurable_const
  K := u.K + u.K
  bound p := by
    rw [abs_of_nonneg (le_max_right ..)]
    exact max_le ((le_abs_self _).trans ((abs_sub _ _).trans
      (add_le_add (u.bound p) (u.mean_bound base))))
      (add_nonneg ((abs_nonneg _).trans (u.bound p)) ((abs_nonneg _).trans (u.bound p)))

def lower (u : Test Sample) : Test Sample where
  f p := max (u.logMean base - u.f p) 0
  meas := (measurable_const.sub u.meas).max measurable_const
  K := u.K + u.K
  bound p := by
    rw [abs_of_nonneg (le_max_right ..)]
    exact max_le ((le_abs_self _).trans ((abs_sub _ _).trans
      (add_le_add (u.mean_bound base) (u.bound p))))
      (add_nonneg ((abs_nonneg _).trans (u.bound p)) ((abs_nonneg _).trans (u.bound p)))

theorem upper_log (u : Test Sample) : (upper u).logMean base ≤ Real.log 2 := by
  have he (p) : Real.exp ((upper u).f p) ≤
      Real.exp (u.f p) / Real.exp (u.logMean base) + 1 := by
    simp only [upper]
    rcases le_total (u.f p - u.logMean base) 0 with h|h
    · rw [max_eq_right h,Real.exp_zero]
      exact le_add_of_nonneg_left (by positivity)
    rw [max_eq_left h,Real.exp_sub]
    exact le_add_of_nonneg_right zero_le_one
  have hi := (u.int_exp base).div_const (Real.exp (u.logMean base))
  have hl := integral_mono ((upper u).int_exp base) (hi.add (integrable_const 1)) he
  simp only [Pi.add_apply] at hl
  rw [integral_add hi (integrable_const 1), integral_div,← u.exp_mean,div_self (Real.exp_pos _).ne',
    integral_const,probReal_univ, one_smul, one_add_one_eq_two] at hl
  rw [← Real.exp_le_exp,Test.exp_mean,Real.exp_log zero_lt_two]
  exact hl

theorem split (u : Test Sample) (P : Measure Sample) [IsProbabilityMeasure P] :
    u.value base P = (∫ p, (upper u).f p ∂P) - ∫ p, (lower u).f p ∂P := by
  rw [← integral_sub ((upper u).integrable P) ((lower u).integrable P)]
  have he (p) : (upper u).f p - (lower u).f p = u.f p - u.logMean base := by
    simp only [upper,lower]
    rcases le_total (u.f p) (u.logMean base) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      ring
    rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),sub_zero]
  simp only [he, Test.value,integral_sub (u.integrable P) (integrable_const _),
    integral_const,probReal_univ,one_smul]

theorem compare (h : Near A Q P δ) (hb : BddAbove (values same base P A))
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (u : Test Sample) (hu : Uses same A u.f) :
    (1+δ)*u.value base P - 2*δ*(cost same base P A + Real.log 2) ≤ u.value base Q ∧
    u.value base Q ≤ (1-δ)*cost same base P A + 2*δ*(cost same base P A + Real.log 2) := by
  have hv : Uses same A (upper u).f := fun p q he => by simp [upper,hu p q he]
  have hw : Uses same A (lower u).f := fun p q he => by simp [lower,hu p q he]
  obtain ⟨hv1,hv2⟩ := h (upper u) hv (fun _ => le_max_right ..)
  obtain ⟨hw1,hw2⟩ := h (lower u) hw (fun _ => le_max_right ..)
  have h₁ : (upper u).value base P ≤ cost same base P A := le_csSup hb ⟨_,hv,rfl⟩
  have h₂ : u.value base P ≤ cost same base P A := le_csSup hb ⟨_,hu,rfl⟩
  have h₃ : (∫ p, (upper u).f p ∂P) ≤ cost same base P A + Real.log 2 := by
    rw [Test.value] at h₁
    linarith only [h₁,upper_log u]
  rw [split u P] at h₂
  rw [split u P, split u Q]
  constructor
  · linarith only [hv1,hw2,mul_le_mul_of_nonneg_left h₃ hδ]
  linarith only [hv2,hw1,mul_le_mul_of_nonneg_left h₃ hδ,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hδ')]

theorem cost_limit {ι : Type} {l : Filter ι} {Q' : ι → Measure Sample}
    [∀ i, IsProbabilityMeasure (Q' i)] (hb : BddAbove (values same base P A))
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in l, Near A (Q' t) P δ) :
    Tendsto (fun t => cost same base (Q' t) A) l (𝓝 (cost same base P A)) := by
  let c := cost same base P A
  let f (δ : ℝ) := (1-δ)*c + 2*δ*(c + Real.log 2)
  have hf : Continuous f := by unfold f; fun_prop
  have hδ : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ 1 :=
    (show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and ((eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    obtain ⟨_,⟨u,hu,rfl⟩,h₀⟩ := exists_lt_of_lt_csSup
      (Window.Ramp.Dual.values_nonempty same base P A) ha
    let g (δ : ℝ) := (1+δ)*u.value base P - 2*δ*(c + Real.log 2)
    have hg : Continuous g := by unfold g; fun_prop
    have ht := (hg.tendsto 0).eventually (lt_mem_nhds (show a < g 0 by simpa [g] using h₀))
    obtain ⟨δ,⟨hd,hu'⟩,ht'⟩ := (hδ.and (ht.filter_mono nhdsWithin_le_nhds)).exists
    filter_upwards [h δ hd] with t hi
    have hq : BddAbove (values same base (Q' t) A) := by
      refine ⟨f δ,?_⟩
      rintro _ ⟨v,hv,rfl⟩
      exact (compare hi hb hd.le hu' v hv).2
    exact (ht'.trans_le (compare hi hb hd.le hu' u hu).1).trans_le (le_csSup hq ⟨u,hu,rfl⟩)
  intro a ha
  have ht := (hf.tendsto 0).eventually (gt_mem_nhds (show f 0 < a by simpa [f,c] using ha))
  obtain ⟨δ,⟨hd,hu⟩,ht'⟩ := (hδ.and (ht.filter_mono nhdsWithin_le_nhds)).exists
  filter_upwards [h δ hd] with t hi
  exact lt_of_le_of_lt (Window.Ramp.Dual.cost_le
    (fun v hv => (compare hi hb hd.le hu v hv).2)) ht'

end Stability

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
