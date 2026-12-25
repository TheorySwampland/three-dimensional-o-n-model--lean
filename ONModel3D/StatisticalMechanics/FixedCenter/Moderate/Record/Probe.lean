module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Binary

/-! The probe inequality. Binary readings with conditional means `m i` are added to a record.
If the linear combinations `∑ i, M y i * m i` are jointly subgaussian, then the posterior
means of these combinations are small in square mean, by the entropy between the old and
the new readings. See research/critical-state/work/moderate.md, section 三, items 3 and 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {Ω A κ : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] [SecondCountableTopology Ω] [TopologicalSpace A] [CompactSpace A] [T2Space A]
  [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype κ] [DecidableEq κ]

variable {Y : Type} [Fintype Y] {ρ : Measure A} [IsProbabilityMeasure ρ] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {f : κ → A → Ω → ℝ} {J₀ S : Finset κ} {s : A → ℝ}
  {m : κ → Ω → ℝ} {c C₁ C₂ : ℝ}

/-- The linear combinations of the conditional means. -/
def combine (J₀ : Finset κ) (M : Y → κ → ℝ) (m : κ → Ω → ℝ) (y : Y) (ω : Ω) : ℝ :=
  ∑ i ∈ J₀, M y i * m i ω

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω] [Fintype κ]
  [DecidableEq κ] [Fintype Y] in
theorem continuous_combine (M : Y → κ → ℝ) (hc : ∀ i, Continuous (m i)) (y : Y) :
    Continuous (combine J₀ M m y) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (hc i)

variable (hf : Kernel ρ f)
include hf

omit [SecondCountableTopology Ω] [CompactSpace A] [T2Space A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype κ] [DecidableEq κ] [Fintype Y] [IsProbabilityMeasure ρ] in
theorem Kernel.moment_combine (M : Y → κ → ℝ) (hc : ∀ i, Continuous (m i)) (y : Y) (x : κ → A) :
    moment μ f S (combine J₀ M m y) x = ∑ i ∈ J₀, M y i * moment μ f S (m i) x := by
  simp only [moment, combine, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun i _ => (hf.integrable_section (hc i) x).const_mul _]
  simp only [integral_const_mul]

/-- The normalization of the test function in the entropy bound. -/
theorem Kernel.split_exp_le (hs : Fair ρ s) (hd : Disjoint J₀ S)
    (hb : ∀ i ∈ J₀, ∀ a ω, f i a ω = 1 + s a * m i ω)
    (hm : ∀ i ∈ J₀, ∀ ω, |m i ω| ≤ 1) (hc : ∀ i, Continuous (m i)) {v : κ → (κ → A) → ℝ}
    (hv : ∀ i, Continuous (v i)) (hl : ∀ i, Local S (v i)) {q : (κ → A) → ℝ}
    (hq : Continuous q) (hlq : Local S q)
    (h : ∀ x, Real.exp (∑ i ∈ J₀, v i x ^ 2) * ∫ ω, Real.exp (∑ i ∈ J₀, v i x * m i ω) ∂μ ≤
      Real.exp (q x)) :
    ∫ x, split μ f J₀ S x * Real.exp (∑ i ∈ J₀, v i x * s (x i) - q x)
      ∂(Measure.pi fun _ => ρ) ≤ 1 := by
  have hψ : Continuous fun x : κ → A => ∑ i ∈ J₀, v i x * s (x i) - q x :=
    (continuous_finsetSum _ fun i _ => (hv i).mul
      (hs.continuous.comp (continuous_apply i))).sub hq
  have hsp := hf.split_continuous (μ := μ) (J₀ := J₀) (S := S)
  have hp : Continuous fun x : κ → A => ∏ i ∈ S, single μ f i (x i) :=
    continuous_finsetProd _ fun i _ => (hf.single_continuous i).comp (continuous_apply i)
  have h1 (x y : κ → A) : split μ f J₀ S (mix S x y) * Real.exp (∑ i ∈ J₀, v i (mix S x y) *
      s (mix S x y i) - q (mix S x y)) = (∏ i ∈ S, single μ f i (x i)) * Real.exp (-q x) *
        (evidence μ f J₀ y * Real.exp (∑ i ∈ J₀, v i x * s (y i))) := by
    have h2 : evidence μ f J₀ (mix S x y) = evidence μ f J₀ y := local_moment _ _ fun i hi =>
      ite_eq_right (Finset.disjoint_left.mp hd hi)
    have h3 : ∏ i ∈ S, single μ f i (mix S x y i) = ∏ i ∈ S, single μ f i (x i) :=
      Finset.prod_congr rfl fun i hi => by rw [mix, ite_eq_left hi]
    have h4 : ∑ i ∈ J₀, v i (mix S x y) * s (mix S x y i) = ∑ i ∈ J₀, v i x * s (y i) :=
      Finset.sum_congr rfl fun i hi => by
        rw [(hl i).mix, mix, ite_eq_right (Finset.disjoint_left.mp hd hi)]
    rw [split, h2, h3, h4, hlq.mix, sub_eq_add_neg, Real.exp_add]
    ring
  refine (integral_mix S (Φ := fun x => split μ f J₀ S x *
    Real.exp (∑ i ∈ J₀, v i x * s (x i) - q x)) (hsp.mul hψ.rexp)).trans_le ?_
  have h5 : ∫ x : κ → A, ∏ i ∈ S, single μ f i (x i) ∂(Measure.pi fun _ => ρ) = 1 := by
    rw [integral_table S fun i a => single μ f i a]
    simp only [hf.integral_single, Finset.prod_const_one]
  rw [← h5]
  have hc2 : Continuous fun p : (κ → A) × (κ → A) =>
      split μ f J₀ S (mix S p.1 p.2) * Real.exp (∑ i ∈ J₀, v i (mix S p.1 p.2) *
        s (mix S p.1 p.2 i) - q (mix S p.1 p.2)) :=
    (hsp.mul hψ.rexp).comp (continuous_mix S)
  refine integral_mono (integrable_continuous (by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := Measure.pi fun _ : κ => ρ) (f := fun x y => split μ f J₀ S (mix S x y) *
        Real.exp (∑ i ∈ J₀, v i (mix S x y) * s (mix S x y i) - q (mix S x y)))
          hc2 isCompact_univ)) (integrable_continuous hp) fun x => ?_
  simp only [h1, integral_const_mul]
  have h6 : 0 ≤ ∏ i ∈ S, single μ f i (x i) := Finset.prod_nonneg fun i _ => (hf.single_pos i _).le
  have h7 := mul_le_mul_of_nonneg_left ((hf.probe_exp_le (μ := μ) hs hb hm hc
    fun i => v i x).trans (h x)) (Real.exp_pos (-q x)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h7
  rw [mul_assoc]
  exact mul_le_of_le_one_right h6 h7

/-- The mean square of the posterior means of the combinations. -/
theorem Kernel.probe_le (hs : Fair ρ s) (hd : Disjoint J₀ S) (hu : J₀ ∪ S = Finset.univ)
    (hc0 : 0 < c) (hlow : ∀ i a ω, c ≤ f i a ω)
    (hb : ∀ i ∈ J₀, ∀ a ω, f i a ω = 1 + s a * m i ω)
    (hm : ∀ i ∈ J₀, ∀ ω, |m i ω| ≤ 1) (hc : ∀ i, Continuous (m i)) (M : Y → κ → ℝ)
    (hC : 0 < C₁ + C₂)
    (h1 : ∀ w : Y → ℝ, ∫ ω, Real.exp (∑ i ∈ J₀, (∑ y, w y * M y i) * m i ω) ∂μ ≤
      Real.exp (C₁ * ∑ y, w y ^ 2))
    (h2 : ∀ w : Y → ℝ, ∑ i ∈ J₀, (∑ y, w y * M y i) ^ 2 ≤ C₂ * ∑ y, w y ^ 2) :
    ∫ x, evidence μ f S x * ∑ y, post μ f S (combine J₀ M m y) x ^ 2 ∂(Measure.pi fun _ => ρ) ≤
      4 * (C₁ + C₂) * (c⁻¹ * ∑ i ∈ S, ∫ a, gap μ ρ f Finset.univ (f i a) (single μ f i a) ∂ρ) := by
  set C := C₁ + C₂ with hCd
  let p : Y → (κ → A) → ℝ := fun y => post μ f S (combine J₀ M m y)
  have hp (y : Y) : Continuous (p y) := hf.post_continuous (continuous_combine M hc y)
  have hpl (y : Y) : Local S (p y) := local_post
  let w : Y → (κ → A) → ℝ := fun y x => (2 * C)⁻¹ * p y x
  have hw (y : Y) : Continuous (w y) := continuous_const.mul (hp y)
  let v : κ → (κ → A) → ℝ := fun i x => ∑ y, w y x * M y i
  have hv (i : κ) : Continuous (v i) := continuous_finsetSum _ fun y _ => (hw y).mul continuous_const
  have hvl (i : κ) : Local S (v i) := fun x y h => by
    simp only [v, w, hpl _ x y h]
  let q : (κ → A) → ℝ := fun x => C * ∑ y, w y x ^ 2
  have hq : Continuous q := continuous_const.mul (continuous_finsetSum _ fun y _ => (hw y).pow 2)
  have hql : Local S q := fun x y h => by
    simp only [q, w, hpl _ x y h]
  have h3 := hf.split_exp_le (μ := μ) (S := S) hs hd hb hm hc hv hvl hq hql fun x => by
    have h4 := mul_le_mul (Real.exp_le_exp.mpr (h2 fun y => w y x)) (h1 fun y => w y x)
      (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
    rw [← Real.exp_add, ← add_mul, add_comm C₂] at h4
    exact h4
  have hψ : Continuous fun x : κ → A => ∑ i ∈ J₀, v i x * s (x i) - q x :=
    (continuous_finsetSum _ fun i _ => (hv i).mul
      (hs.continuous.comp (continuous_apply i))).sub hq
  have h5 := (hf.variation_le (μ := μ) hψ h3).trans (hf.entropy_le hc0 hlow hd)
  rw [hu] at h5
  have hE := hf.evidence_continuous (μ := μ) (J := Finset.univ)
  have hE' := hf.evidence_continuous (μ := μ) (J := S)
  have h6 : ∫ x, evidence μ f Finset.univ x * (∑ i ∈ J₀, v i x * s (x i) - q x)
      ∂(Measure.pi fun _ => ρ) =
        ∫ x, (4 * C)⁻¹ * (evidence μ f S x * ∑ y, p y x ^ 2) ∂(Measure.pi fun _ => ρ) := by
    have e1 (x : κ → A) : evidence μ f Finset.univ x * (∑ i ∈ J₀, v i x * s (x i) - q x) =
        ∑ i ∈ J₀, v i x * s (x i) * evidence μ f Finset.univ x -
          q x * moment μ f Finset.univ (fun _ => 1) x := by
      rw [mul_sub, Finset.mul_sum, evidence, mul_comm (q x)]
      exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => mul_comm _ _)
    simp only [e1]
    have hi1 (i : κ) : Integrable (fun x => v i x * s (x i) * evidence μ f Finset.univ x)
        (Measure.pi fun _ : κ => ρ) := integrable_continuous
      (((hv i).mul (hs.continuous.comp (continuous_apply i))).mul hE)
    have hi2 (i : κ) : Integrable (fun x => v i x * moment μ f S (m i) x)
        (Measure.pi fun _ : κ => ρ) :=
      integrable_continuous ((hv i).mul (hf.moment_continuous (hc i)))
    have hi3 (K : Finset κ) : Integrable (fun x => q x * moment μ f K (fun _ => 1) x)
        (Measure.pi fun _ : κ => ρ) :=
      integrable_continuous (hq.mul (hf.moment_continuous continuous_const))
    rw [integral_sub (integrable_finsetSum _ fun i _ => hi1 i) (hi3 Finset.univ),
      integral_finsetSum _ fun i _ => hi1 i, hf.integral_marginal (Finset.subset_univ S) hq hql
        continuous_const]
    have e2 (i : κ) (hi : i ∈ J₀) := hf.integral_sign (μ := μ) (J := Finset.univ) hs
      (Finset.disjoint_left.mp hd hi) (Finset.subset_univ _) (hb i hi) (hc i) (hv i) (hvl i)
    rw [Finset.sum_congr rfl e2, ← integral_finsetSum _ fun i _ => hi2 i,
      ← integral_sub (integrable_finsetSum _ fun i _ => hi2 i) (hi3 S)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have e3 : ∑ i ∈ J₀, v i x * moment μ f S (m i) x =
        ∑ y, w y x * (evidence μ f S x * p y x) := by
      have e4 (y : Y) : evidence μ f S x * p y x = ∑ i ∈ J₀, M y i * moment μ f S (m i) x :=
        (hf.evidence_mul_post x).trans (hf.moment_combine M hc y x)
      simp only [e4, v, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    simp only [e3]
    change _ - C * (∑ y, w y x ^ 2) * evidence μ f S x = _
    simp only [w, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h0 : C ≠ 0 := hC.ne'
    field_simp
    ring
  rw [h6, integral_const_mul, inv_mul_le_iff₀ (by positivity)] at h5
  exact h5

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
