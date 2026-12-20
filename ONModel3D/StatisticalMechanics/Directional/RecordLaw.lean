module

public import ONModel3D.StatisticalMechanics.Directional.Resample
public import ONModel3D.StatisticalMechanics.Directional.Density

/-! Probability of an observable record and the corresponding conditional
spin law for an arbitrary initial measure, ising-ii/random.md, lines 23–32
and 114. Only the labels on the specified set are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ}

namespace Channel

variable (M : Channel N β) {U B S : Finset Site} {i j : Site} {b b' : Boundary N}
    {σ τ : SpinConfiguration N} {F : SpinConfiguration N → ℝ}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}

abbrev Word (B : Finset Site) := ↥B → M.Letter

def extend (B : Finset Site) (u : M.Word B) : M.Record :=
  fill B (fun _ => Classical.choice M.nonempty) u

def mass (B : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N)) (z : M.Record) :=
  ∫ σ, M.likelihood B z σ ∂μ.toMeasure

def law (B : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N)) (u : M.Word B) :=
  M.mass B μ (M.extend B u)

theorem mass_pos (B : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N)) (z : M.Record) :
    0 < M.mass B μ z := by
  have h := M.likelihood_pos B z
  rw [mass,integral_pos_iff_support_of_nonneg (fun x => (h x).le)
    ((M.likelihood_continuous _ _).integrable_of_hasCompactSupport (.of_compactSpace _)),
    Set.eq_univ_of_forall (s := Function.support (M.likelihood B z))
      (fun x => (h x).ne'),measure_univ]
  exact zero_lt_one

theorem law_pos (B : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N)) (u : M.Word B) :
    0 < M.law B μ u := M.mass_pos B μ _

def post (B : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N)) (z : M.Record) :
    Density μ.toMeasure where
  val σ := M.likelihood B z σ / M.mass B μ z
  continuous := (M.likelihood_continuous B z).div_const _
  pos σ := div_pos (M.likelihood_pos B z σ) (M.mass_pos B μ z)
  total := by rw [integral_div]; exact div_self (M.mass_pos _ _ _).ne'

theorem post_eq (B : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N))
    (z : M.Record) (F : SpinConfiguration N → ℝ) :
    (∫ σ, F σ ∂(M.post B μ z).law.toMeasure) =
      (∫ σ, M.likelihood B z σ * F σ ∂μ.toMeasure) / M.mass B μ z := by
  rw [Density.integral,← integral_div]
  exact integral_congr_ae (ae_of_all _ fun _ => div_mul_eq_mul_div _ _ _)

theorem likelihood_extend (B : Finset Site) (u : M.Word B) (σ : SpinConfiguration N) :
    M.likelihood B (M.extend B u) σ = ∏ i : ↥B, M.draw σ i.val (u i) := by
  rw [likelihood,← Finset.prod_coe_sort B]
  simp only [extend,fill,dite_eq_left (Subtype.property _),draw]

theorem sum_likelihood (B : Finset Site) (σ : SpinConfiguration N) :
    ∑ u : M.Word B, M.likelihood B (M.extend B u) σ = 1 := by
  simp only [M.likelihood_extend,draw]
  rw [← Fintype.prod_sum (fun i : ↥B => M.prob (σ i.val))]
  simp only [M.prob_sum,Finset.prod_const_one]

theorem sum_law (B : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N)) :
    ∑ u, M.law B μ u = 1 := by
  unfold law mass
  rw [← integral_finsetSum _ (fun u _ =>
    (M.likelihood_continuous B (M.extend B u)).integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [M.sum_likelihood,integral_const,probReal_univ,one_smul]

theorem total_expectation (B : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N))
    (hf : Continuous F) :
    (∑ u, M.law B μ u * ∫ σ, F σ ∂(M.post B μ (M.extend B u)).law.toMeasure) =
      ∫ σ, F σ ∂μ.toMeasure := by
  have h (u : M.Word B) :
      M.law B μ u * (∫ σ, F σ ∂(M.post B μ (M.extend B u)).law.toMeasure) =
        ∫ σ, M.likelihood B (M.extend B u) σ * F σ ∂μ.toMeasure := by
    rw [law,M.post_eq,mul_div_cancel₀ _ (M.mass_pos _ _ _).ne']
  simp only [h]
  have hi (u : M.Word B) : Integrable
      (fun σ => M.likelihood B (M.extend B u) σ * F σ) μ.toMeasure :=
    ((M.likelihood_continuous B (M.extend B u)).mul hf).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [← integral_finsetSum _ (fun u _ => hi u)]
  simp only [← Finset.sum_mul,M.sum_likelihood,one_mul]

theorem law_average (B : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N))
    (w : M.Record → ℝ) {c : ℝ}
    (h : ∀ (x : SpinConfiguration N) (z : M.Record), avg (M.draw x) B z w ≤ c) :
    (∑ u, M.law B μ u * w (M.extend B u)) ≤ c := by
  unfold law mass
  simp only [← integral_mul_const]
  have hi (u : M.Word B) : Integrable
      (fun σ => M.likelihood B (M.extend B u) σ * w (M.extend B u)) μ.toMeasure :=
    ((M.likelihood_continuous B (M.extend B u)).mul continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [← integral_finsetSum _ (fun u _ => hi u)]
  refine le_trans (integral_mono (integrable_finsetSum _ (fun u _ => hi u)) (integrable_const c)
    ?_) (by simp)
  intro σ
  simp only [M.likelihood_extend]
  exact h σ (fun _ => Classical.choice M.nonempty)

end Channel

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
