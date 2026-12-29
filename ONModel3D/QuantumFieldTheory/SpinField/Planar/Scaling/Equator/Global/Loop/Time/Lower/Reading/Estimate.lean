module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Reading.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Covariance is stable under bounded L¹ approximation and under
convergence of the three finite-window expectations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Reading

open Filter Finset MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Plane (Bit block block_mono data sample word)
open Light.Wave (restrictBits)
open Stress.Fixed.Gap.Report (Test)

def covariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f g : Ω → ℝ) : ℝ :=
  (∫ σ, f σ*g σ ∂μ) - (∫ σ, f σ ∂μ)*(∫ σ, g σ ∂μ)

theorem abs_product_gap {a b c d : ℝ} (ha : |a| ≤ 1) (hd : |d| ≤ 1) :
    |a*b-c*d| ≤ |a-c|+|b-d| := by
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,add_comm |a-c|]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha)
    (mul_le_of_le_one_right (abs_nonneg _) hd)

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  {f g f' g' : Ω → ℝ}

private theorem integral_bound (hf : Test f 1) : |∫ σ, f σ ∂μ| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := 1)
    (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hf.2 σ))).trans_eq
    (by simp)

private theorem integral_gap (hf : Test f 1) (hf' : Test f' 1) :
    |(∫ σ, f σ ∂μ) - ∫ σ, f' σ ∂μ| ≤ ∫ σ, |f σ-f' σ| ∂μ := by
  rw [← integral_sub (hf.integrable μ) (hf'.integrable μ)]
  exact abs_integral_le_integral_abs

theorem covariance_gap (hf : Test f 1) (hg : Test g 1) (hf' : Test f' 1) (hg' : Test g' 1) :
    |covariance μ f g - covariance μ f' g'| ≤
      2*((∫ σ, |f σ-f' σ| ∂μ) + ∫ σ, |g σ-g' σ| ∂μ) := by
  let A := ∫ σ, |f σ-f' σ| ∂μ
  let B := ∫ σ, |g σ-g' σ| ∂μ
  have hfg : Test (fun σ => f σ*g σ) 1 := by simpa only [mul_one] using hf.mul hg
  have hfg' : Test (fun σ => f' σ*g' σ) 1 := by simpa only [mul_one] using hf'.mul hg'
  have hp : |(∫ σ, f σ*g σ ∂μ) - ∫ σ, f' σ*g' σ ∂μ| ≤ A+B := by
    refine (integral_gap μ hfg hfg').trans ?_
    have h₁ := ((hf.integrable μ).sub (hf'.integrable μ)).abs
    have h₂ := ((hg.integrable μ).sub (hg'.integrable μ)).abs
    refine (integral_mono (((hf.mul hg).integrable μ).sub ((hf'.mul hg').integrable μ)).abs
      (h₁.add h₂) (fun σ => abs_product_gap (hf.2 σ) (hg'.2 σ))).trans_eq ?_
    exact integral_add h₁ h₂
  have hq : |(∫ σ, f σ ∂μ)*(∫ σ, g σ ∂μ) -
      (∫ σ, f' σ ∂μ)*(∫ σ, g' σ ∂μ)| ≤ A+B :=
    (abs_product_gap (integral_bound μ hf) (integral_bound μ hg')).trans
      (add_le_add (integral_gap μ hf hf') (integral_gap μ hg hg'))
  unfold covariance
  rw [show ∀ a b c d : ℝ, a-b-(c-d) = (a-c)-(b-d) from fun _ _ _ _ => by ring]
  exact (abs_sub _ _).trans ((add_le_add hp hq).trans_eq (by ring))

theorem digits_volume {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (W : Finset Sweep.Site) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) (f : UniqueCFT.Entropy.Pattern (block k W) → ℝ) (hf : ∀ p, |f p| ≤ 4) :
    ∀ᶠ n in atTop, |(∫ σ, f (readPattern (block k W) (word σ)) ∂(sample n).toMeasure) -
      (∫ σ, f (readPattern (block k W) (word σ)) ∂ν.toMeasure)| ≤ ε := by
  have he (ν' : ProbabilityMeasure (SpinConfiguration 2)) :
      (∑ p, UniqueCFT.Entropy.weight (data ν') p * f p) =
        ∫ σ, f (readPattern (block k W) (word σ)) ∂ν'.toMeasure := by
    rw [integral_table (data ν') f,Plane.data,ProbabilityMeasure.toMeasure_map]
    have hm : Measurable (readPattern (block k W)) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    exact integral_map Plane.measurable_word.aemeasurable
      ((measurable_of_countable f).comp hm).aestronglyMeasurable
  filter_upwards [Recovery.Plane.Hole.Volume.eventually_digits hν W hε] with n hn
  simpa only [he] using hn k f hf

theorem test_table {D : Finset Bit} {f : UniqueCFT.Entropy.Pattern D → ℝ}
    (hf : ∀ p, f p ∈ Set.Icc (0:ℝ) 1) : Test (fun σ => f (readPattern D (word σ))) 1 := by
  refine ⟨(measurable_of_countable f).comp
    ((Measurable.of_eval fun _ => measurable_pi_apply _).comp Plane.measurable_word),fun σ => ?_⟩
  rw [abs_of_nonneg (hf _).1]
  exact (hf _).2

theorem covariance_data (ν : ProbabilityMeasure (SpinConfiguration 2)) {D E : Finset Bit}
    (f : UniqueCFT.Entropy.Pattern D → ℝ) (g : UniqueCFT.Entropy.Pattern E → ℝ) :
    covariance (data ν).toMeasure (fun ω => f (readPattern D ω)) (fun ω => g (readPattern E ω)) =
      covariance ν.toMeasure (fun σ => f (readPattern D (word σ))) (fun σ => g (readPattern E (word σ))) := by
  have h (v : (Bit → Bool) → ℝ) (hv : Measurable v) :
      (∫ ω, v ω ∂(data ν).toMeasure) = ∫ σ, v (word σ) ∂ν.toMeasure := by
    rw [Plane.data,ProbabilityMeasure.toMeasure_map,
      integral_map Plane.measurable_word.aemeasurable hv.aestronglyMeasurable]
  have hf : Measurable (fun ω => f (readPattern D ω)) :=
    (measurable_of_countable f).comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hg : Measurable (fun ω => g (readPattern E ω)) :=
    (measurable_of_countable g).comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  unfold covariance
  rw [h (fun ω => f (readPattern D ω)*g (readPattern E ω)) (hf.mul hg),h _ hf,h _ hg]

theorem eventually_covariance {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (A B : Finset Sweep.Site) (j k : ℕ)
    (f : UniqueCFT.Entropy.Pattern (block j A) → ℝ)
    (g : UniqueCFT.Entropy.Pattern (block k B) → ℝ)
    (hf : ∀ p, f p ∈ Set.Icc (0:ℝ) 1) (hg : ∀ p, g p ∈ Set.Icc (0:ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    let F := fun σ => f (readPattern (block j A) (word σ))
    let G := fun σ => g (readPattern (block k B) (word σ))
    ∀ᶠ n in atTop, |covariance (sample n).toMeasure F G - covariance ν.toMeasure F G| ≤ 3*ε := by
  intro F G
  let W := A ∪ B
  let l := max j k
  let F₀ (p : UniqueCFT.Entropy.Pattern (block l W)) := f (restrictBits
    (block_mono (le_max_left j k) (subset_union_left : A ⊆ W)) p)
  let G₀ (p : UniqueCFT.Entropy.Pattern (block l W)) := g (restrictBits
    (block_mono (le_max_right j k) (subset_union_right : B ⊆ W)) p)
  have hf' (p) : |F₀ p| ≤ 1 := (abs_of_nonneg (hf _).1).trans_le (hf _).2
  have hg' (p) : |G₀ p| ≤ 1 := (abs_of_nonneg (hg _).1).trans_le (hg _).2
  have hf₄ (p) : |F₀ p| ≤ 4 := (hf' p).trans (by norm_num)
  have hg₄ (p) : |G₀ p| ≤ 4 := (hg' p).trans (by norm_num)
  have hfg₄ (p) : |F₀ p * G₀ p| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf' p)).trans (hg₄ p)
  filter_upwards [digits_volume hν W l hε F₀ hf₄,digits_volume hν W l hε G₀ hg₄,
    digits_volume hν W l hε (fun p => F₀ p*G₀ p) hfg₄] with n hF hG hFG
  change |(∫ σ, F σ ∂(sample n).toMeasure) - ∫ σ, F σ ∂ν.toMeasure| ≤ ε at hF
  change |(∫ σ, G σ ∂(sample n).toMeasure) - ∫ σ, G σ ∂ν.toMeasure| ≤ ε at hG
  change |(∫ σ, F σ*G σ ∂(sample n).toMeasure) - ∫ σ, F σ*G σ ∂ν.toMeasure| ≤ ε at hFG
  have hprod := (abs_product_gap (integral_bound (sample n).toMeasure (test_table hf))
    (integral_bound ν.toMeasure (test_table hg))).trans (add_le_add hF hG)
  unfold covariance
  rw [show ∀ a b c d : ℝ, a-b-(c-d) = (a-c)-(b-d) from fun _ _ _ _ => by ring]
  exact (abs_sub _ _).trans ((add_le_add hFG hprod).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Reading
end
