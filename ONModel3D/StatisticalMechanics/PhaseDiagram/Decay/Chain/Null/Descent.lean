module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Input

/-! Descent along one normal, item 2 of the survey. A pairing of two observables on the two
sides of a plane is bounded by its values after far shifts of one of them along the normal,
because the reflected form of `V ^ l * (1 - V) ^ m`, `l ≥ 1`, is positive and at most
`1 / (m + 1)`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open MeasureTheory ProbabilityTheory
open QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection (complex_split complex_continuous)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState IsLocalL2 translate)
open scoped ComplexConjugate

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {A B : Set Site}
  {F G Φ Q : SpinConfiguration N → ℂ} {k : ℤ} {n : Normal}

/-- The pairing of two observables, the second one reflected in the plane at height `k`. -/
def across (ν : ProbabilityMeasure (SpinConfiguration N)) (n : Normal) (k : ℤ)
    (F G : SpinConfiguration N → ℂ) : ℝ :=
  ∫ σ, (F σ * conj (G (σ ∘ n.mirror k))).re ∂ν.toMeasure

theorem echo_eq (ν : ProbabilityMeasure (SpinConfiguration N)) (n : Normal) (k : ℤ)
    (F : SpinConfiguration N → ℂ) : echo ν n k F = across ν n k F F := rfl

theorem integrable_re (hF : Continuous F) : Integrable (fun σ => (F σ).re) ν.toMeasure :=
  (Complex.continuous_re.comp hF).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem continuous_pair (hF : Continuous F) (hG : Continuous G) (n : Normal) (k : ℤ) :
    Continuous fun σ => F σ * conj (G (σ ∘ n.mirror k)) :=
  hF.mul (Complex.continuous_conj.comp (complex_continuous hG n k))

private theorem local_real {f : SpinConfiguration N → ℝ} (hf : Continuous f)
    (hfl : ∀ σ τ, Set.EqOn σ τ B → f σ = f τ) : IsLocalL2 ν.toMeasure B f :=
  ⟨hf.measurable,hf.memLp_of_hasCompactSupport (.of_compactSpace _),fun σ τ h => hfl σ τ h⟩

/-- The reflected pairings of a real observable, with the mean kept. -/
private theorem scalar_moments (hr : IsReflectionPositiveState ν.toMeasure) (hB : B.Finite)
    (hBs : ∀ x ∈ B, k ≤ n.ht x) {f : SpinConfiguration N → ℝ} (hf : Continuous f)
    (hfl : ∀ σ τ, Set.EqOn σ τ B → f σ = f τ) :
    ∃ m : FiniteMeasure (Set.Icc (0:ℝ) 1), ∀ j : ℕ,
      (∫ s, (s:ℝ) ^ j ∂(m : Measure (Set.Icc (0:ℝ) 1))) =
        ∫ σ, f σ * f (σ ∘ n.mirror (k - j)) ∂ν.toMeasure := by
  have hL := local_real (ν := ν) hf hfl
  obtain ⟨m,hm⟩ := Stiffness.Continuity.pair_moments n hr hB hBs hL
  let c : NNReal := ⟨(∫ σ, f σ ∂ν.toMeasure) ^ 2,sq_nonneg _⟩
  let one : Set.Icc (0:ℝ) 1 := ⟨1,by simp⟩
  let d : FiniteMeasure (Set.Icc (0:ℝ) 1) := ⟨c • Measure.dirac one,inferInstance⟩
  refine ⟨m + d,fun j => ?_⟩
  have hi (μ : FiniteMeasure (Set.Icc (0:ℝ) 1)) :
      Integrable (fun s : Set.Icc (0:ℝ) 1 => (s:ℝ) ^ j) (μ : Measure (Set.Icc (0:ℝ) 1)) :=
    (continuous_subtypeVal.pow j).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 : ((m + d : FiniteMeasure (Set.Icc (0:ℝ) 1)) : Measure (Set.Icc (0:ℝ) 1)) =
      (m : Measure (Set.Icc (0:ℝ) 1)) + c • Measure.dirac one := rfl
  have h2 : (∫ s : Set.Icc (0:ℝ) 1, (s:ℝ) ^ j ∂(c • Measure.dirac one)) =
      (∫ σ, f σ ∂ν.toMeasure) ^ 2 := by
    rw [integral_smul_nnreal_measure,integral_dirac]
    simp only [one,one_pow,NNReal.smul_def,smul_eq_mul,mul_one]
    rfl
  have ht := n.mirror_preserving hr (k - j)
  have h3 : (∫ σ, f (σ ∘ n.mirror (k - j)) ∂ν.toMeasure) = ∫ σ, f σ ∂ν.toMeasure := by
    rw [← integral_map ht.aemeasurable hf.aestronglyMeasurable,ht.map_eq]
  have h4 : MemLp (fun σ => f (σ ∘ n.mirror (k - j))) 2 ν.toMeasure :=
    hL.memLp.comp_measurePreserving ht
  rw [h1]
  refine (integral_add_measure (hi m) (hi d)).trans ?_
  rw [show ((d : FiniteMeasure (Set.Icc (0:ℝ) 1)) : Measure (Set.Icc (0:ℝ) 1)) =
    c • Measure.dirac one from rfl,h2,hm,Normal.pair,covariance_eq_sub hL.memLp h4,h3,sq,
    sub_add_cancel]
  rfl

/-- The reflected squares of an observable at the planes below it are the moments of a
finite measure on the unit interval. -/
theorem echo_moments (hr : IsReflectionPositiveState ν.toMeasure) (hB : B.Finite)
    (hBs : ∀ x ∈ B, k ≤ n.ht x) (hG : Continuous G)
    (hGl : ∀ σ τ, Set.EqOn σ τ B → G σ = G τ) :
    ∃ m : FiniteMeasure (Set.Icc (0:ℝ) 1), ∀ j : ℕ,
      (∫ s, (s:ℝ) ^ j ∂(m : Measure (Set.Icc (0:ℝ) 1))) = echo ν n (k - j) G := by
  obtain ⟨m,hm⟩ := scalar_moments (n := n) hr hB hBs (Complex.continuous_re.comp hG)
    fun σ τ h => congrArg Complex.re (hGl σ τ h)
  obtain ⟨m',hm'⟩ := scalar_moments (n := n) hr hB hBs (Complex.continuous_im.comp hG)
    fun σ τ h => congrArg Complex.im (hGl σ τ h)
  refine ⟨m + m',fun j => ?_⟩
  have hi (μ : FiniteMeasure (Set.Icc (0:ℝ) 1)) :
      Integrable (fun s : Set.Icc (0:ℝ) 1 => (s:ℝ) ^ j) (μ : Measure (Set.Icc (0:ℝ) 1)) :=
    (continuous_subtypeVal.pow j).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [FiniteMeasure.toMeasure_add,integral_add_measure (hi m) (hi m'),hm,hm',echo,
    complex_split ν hG (complex_continuous hG n _)]
  rfl

theorem across_comm (hr : IsReflectionPositiveState ν.toMeasure) (hF : Continuous F)
    (hG : Continuous G) : across ν n k F G = across ν n k G F := by
  have ht := n.mirror_preserving hr k
  have hc := Complex.continuous_re.comp (continuous_pair hF hG n k)
  have h : (∫ σ, (F (σ ∘ n.mirror k) * conj (G ((σ ∘ n.mirror k) ∘ n.mirror k))).re
      ∂ν.toMeasure) = across ν n k F G := by
    have h1 := integral_map (μ := ν.toMeasure) ht.aemeasurable
      (f := fun σ => (F σ * conj (G (σ ∘ n.mirror k))).re) hc.aestronglyMeasurable
    rw [ht.map_eq] at h1
    exact h1.symm
  rw [← h]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have h1 : (σ ∘ n.mirror k) ∘ n.mirror k = σ :=
    funext fun x => congrArg σ (n.mirror_involutive k x)
  simp only [h1,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

/-- The form of a real combination. -/
theorem echo_add (hr : IsReflectionPositiveState ν.toMeasure) (hF : Continuous F)
    (hG : Continuous G) (t : ℝ) : echo ν n k (fun σ => (t:ℂ) * F σ + G σ) =
      echo ν n k F * (t * t) + 2 * across ν n k F G * t + echo ν n k G := by
  have h := across_comm (n := n) (k := k) hr hF hG
  have hi {F G : SpinConfiguration N → ℂ} (hF : Continuous F) (hG : Continuous G) :=
    integrable_re (ν := ν) (continuous_pair hF hG n k)
  have h1 (σ : SpinConfiguration N) : (((t:ℂ) * F σ + G σ) *
      conj ((t:ℂ) * F (σ ∘ n.mirror k) + G (σ ∘ n.mirror k))).re =
        (t * t * (F σ * conj (F (σ ∘ n.mirror k))).re + t * (F σ * conj (G (σ ∘ n.mirror k))).re) +
        (t * (G σ * conj (F (σ ∘ n.mirror k))).re + (G σ * conj (G (σ ∘ n.mirror k))).re) := by
    simp only [Complex.mul_re,Complex.add_re,Complex.add_im,Complex.mul_im,
      Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  simp only [echo,h1]
  have h2 : Integrable (fun σ => t * t * (F σ * conj (F (σ ∘ n.mirror k))).re +
      t * (F σ * conj (G (σ ∘ n.mirror k))).re) ν.toMeasure :=
    ((hi hF hF).const_mul _).add ((hi hF hG).const_mul _)
  have h3 : Integrable (fun σ => t * (G σ * conj (F (σ ∘ n.mirror k))).re +
      (G σ * conj (G (σ ∘ n.mirror k))).re) ν.toMeasure := ((hi hG hF).const_mul _).add (hi hG hG)
  rw [integral_add h2 h3,integral_add ((hi hF hF).const_mul _) ((hi hF hG).const_mul _),
    integral_add ((hi hG hF).const_mul _) (hi hG hG),
    integral_const_mul,integral_const_mul,integral_const_mul]
  change t * t * across ν n k F F + t * across ν n k F G + (t * across ν n k G F +
    across ν n k G G) = across ν n k F F * (t * t) + 2 * across ν n k F G * t + across ν n k G G
  rw [h]
  ring

/-- The bound `x ^ l * (1 - x) ^ m ≤ 1 / (m + 1)` for `l ≥ 1`. -/
theorem power_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    x ^ l * (1 - x) ^ m ≤ ((m:ℝ) + 1)⁻¹ := by
  have h2 : x ^ l ≤ x := pow_le_of_le_one h0 h1 (by omega)
  have h3 : 0 ≤ 1 - x := sub_nonneg.mpr h1
  have h4 : ((m:ℝ) + 1) * (x * (1 - x) ^ m) ≤ 1 - (1 - x) ^ (m + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h5 : x * (1 - x) ^ (m + 1) ≤ x * (1 - x) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h3 (by linarith) (by omega)) h0
      have h6 : (1 - x) ^ (m + 1 + 1) = (1 - x) ^ (m + 1) - x * (1 - x) ^ (m + 1) := by ring
      push_cast
      rw [h6]
      nlinarith [mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ (m:ℝ) + 1)]
  refine (mul_le_mul_of_nonneg_right h2 (pow_nonneg h3 m)).trans ?_
  rw [← one_div,le_div_iff₀' (by positivity)]
  linarith [pow_nonneg h3 (m + 1)]

/-- The form of `V ^ l * (1 - V) ^ m` for the shift `V` by `w` steps. -/
def form (ν : ProbabilityMeasure (SpinConfiguration N)) (n : Normal) (k : ℤ) (w l m : ℕ)
    (F G : SpinConfiguration N → ℂ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), (-1) ^ i * (m.choose i : ℝ) *
    across ν n (k - ((w * (l + i) : ℕ) : ℤ)) F G

theorem form_bound (hr : IsReflectionPositiveState ν.toMeasure) (hB : B.Finite)
    (hBs : ∀ x ∈ B, k ≤ n.ht x) (hG : Continuous G)
    (hGl : ∀ σ τ, Set.EqOn σ τ B → G σ = G τ) (w : ℕ) {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    0 ≤ form ν n k w l m G G ∧ form ν n k w l m G G ≤ echo ν n k G / ((m:ℝ) + 1) := by
  obtain ⟨μ,hμ⟩ := echo_moments (n := n) hr hB hBs hG hGl
  have hi {f : ℝ → ℝ} (hf : Continuous f) : Integrable (fun s : Set.Icc (0:ℝ) 1 => f s)
      (μ : Measure (Set.Icc (0:ℝ) 1)) :=
    (hf.comp continuous_subtypeVal).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 : form ν n k w l m G G =
      ∫ s : Set.Icc (0:ℝ) 1, ((s:ℝ) ^ w) ^ l * (1 - (s:ℝ) ^ w) ^ m ∂(μ : Measure _) := by
    simp only [form,← echo_eq,← hμ]
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => hi (f := fun s => (-1) ^ i * (m.choose i : ℝ) *
      s ^ (w * (l + i))) (by fun_prop)]
    refine integral_congr_ae (.of_forall fun s => ?_)
    change _ = ((s:ℝ) ^ w) ^ l * (1 - (s:ℝ) ^ w) ^ m
    rw [sub_eq_neg_add,add_pow,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow,mul_one,neg_pow,pow_mul,pow_add]
    ring
  have h2 : echo ν n k G = ∫ s : Set.Icc (0:ℝ) 1, (1:ℝ) ∂(μ : Measure _) := by
    have h3 := hμ 0
    simp only [pow_zero,Nat.cast_zero,sub_zero] at h3
    exact h3.symm
  have h4 (s : Set.Icc (0:ℝ) 1) : 0 ≤ (s:ℝ) ^ w ∧ (s:ℝ) ^ w ≤ 1 :=
    ⟨pow_nonneg s.2.1 w,pow_le_one₀ s.2.1 s.2.2⟩
  rw [h1,h2,div_eq_mul_inv,mul_comm,← integral_const_mul]
  refine ⟨integral_nonneg fun s => mul_nonneg (pow_nonneg (h4 s).1 l)
    (pow_nonneg (sub_nonneg.mpr (h4 s).2) m),integral_mono (hi (f := fun s => (s ^ w) ^ l *
      (1 - s ^ w) ^ m) (by fun_prop)) (integrable_const _) fun s => ?_⟩
  change _ ≤ ((m:ℝ) + 1)⁻¹ * 1
  rw [mul_one]
  exact power_le (h4 s).1 (h4 s).2 hl m

theorem form_sq_le (hr : IsReflectionPositiveState ν.toMeasure) (hA : A.Finite)
    (hAs : ∀ x ∈ A, k ≤ n.ht x) (hF : Continuous F) (hFl : ∀ σ τ, Set.EqOn σ τ A → F σ = F τ)
    (hB : B.Finite) (hBs : ∀ x ∈ B, k ≤ n.ht x) (hG : Continuous G)
    (hGl : ∀ σ τ, Set.EqOn σ τ B → G σ = G τ) (w : ℕ) {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    form ν n k w l m F G ^ 2 ≤ form ν n k w l m F F * form ν n k w l m G G := by
  refine QFTInfra.LatticeMaximalCorrelation.sq_le_of_quadratic fun t => ?_
  have h := (form_bound (n := n) (G := fun σ => (t:ℂ) * F σ + G σ) hr (hA.union hB)
    (fun x hx => hx.elim (hAs x) (hBs x)) ((continuous_const.mul hF).add hG)
    (fun σ τ h => by
      rw [hFl σ τ (h.mono Set.subset_union_left),hGl σ τ (h.mono Set.subset_union_right)])
    w hl m).1
  have h1 : form ν n k w l m (fun σ => (t:ℂ) * F σ + G σ) (fun σ => (t:ℂ) * F σ + G σ) =
      form ν n k w l m F F * (t * t) + 2 * form ν n k w l m F G * t + form ν n k w l m G G := by
    simp only [form,← echo_eq,echo_add hr hF hG]
    simp only [mul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
    congr 1
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  rwa [h1] at h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
