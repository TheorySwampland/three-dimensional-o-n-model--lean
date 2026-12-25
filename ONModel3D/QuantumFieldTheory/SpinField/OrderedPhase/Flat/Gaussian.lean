module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Identification
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.GaussianMoment
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.GaussianStationary
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.GaussianScale
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ClusterLimit
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Centering

/-! A field limit with a Newton two-point function is Gaussian in every
normalization of the lattice field, as needed for the one-step flat limits of
large-charge/exponent.md. Joint positivity and the component pressure give the
local moments, and the reflected Laplace insertion gives the Wick recursion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat

open Filter MeasureTheory QFTInfra.Foundation
open Critical (RealTest MomentFamily RepresentsMoments componentTest projectTest
  IsSpinSymmetric HasPositiveSpinMoments HasComponentPressure)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {s : ℕ → ℝ} {R : ℕ → Scale}
  {μ : FieldLaw N}

theorem even_pow_sum_le (a : Fin N → ℝ) (m : ℕ) :
    (∑ i, a i) ^ (2*m) ≤ (N : ℝ) ^ (2*m) * ∑ i, (a i) ^ (2*m) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => |a i|)
    ⟨(⟨0,N.pos⟩ : Fin N),Finset.mem_univ _⟩
  have h : |∑ j, a j| ≤ N * |a i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hi).trans_eq ?_)
    simp
  have he : Even (2*m) := even_two_mul m
  rw [← he.pow_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h _).trans ?_
  rw [mul_pow,he.pow_abs]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => (a j) ^ (2*m))
    (fun j _ => he.pow_nonneg _) (Finset.mem_univ i)) (by positivity)

/-- One component supported in a ball has the even moments of the free field. -/
theorem ScaledLimit.component_moment_le (h : ScaledLimit ν s R μ) (hs : IsSpinSymmetric ν)
    (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν) {i : Fin N} {c : ℝ}
    (hc : ∀ u v : RealTest, HasCompactSupport (⇑u) → HasCompactSupport (⇑v) →
      (∫ ω, ω (componentTest i u) * ω (componentTest i v) ∂μ.toMeasure) = c * newtonPair u v)
    {χ : RealTest} (hχ : HasCompactSupport (⇑χ)) (hχ0 : ∀ y, 0 ≤ χ y)
    (hχ1 : ∀ y : Point 2, ‖y‖ ≤ 1 → χ y = 1) (m : ℕ) (x : Point 2) {r A : ℝ} (hr : 0 < r)
    (hA : 0 ≤ A) (f : RealTest) (hf : ∀ y, |f y| ≤ A) (hsf : ∀ y, r < ‖y - x‖ → f y = 0) :
    (∫ ω, (ω (componentTest i f)) ^ (2*m) ∂μ.toMeasure) ≤
      2 * (4 * Real.exp 1 * m) ^ m * |c * newtonPair χ χ| ^ m * (r ^ 5 * A ^ 2) ^ m := by
  let g := scaledWindow χ x hr
  have hg : HasCompactSupport (⇑g) := scaledWindow_compact hχ x hr
  have hg0 (y : Point 2) : 0 ≤ g y := (hχ0 _).trans_eq (scaledWindow_apply χ x hr y).symm
  have hd (y : Point 2) : |f y| ≤ (A • g) y := by
    rw [smul_apply,smul_eq_mul]
    rcases le_or_gt ‖y - x‖ r with hy | hy
    · have h1 : g y = 1 := by
        rw [scaledWindow_apply]
        apply hχ1
        rwa [norm_smul,norm_inv,Real.norm_of_nonneg hr.le,inv_mul_le_iff₀ hr,mul_one]
      rw [h1,mul_one]
      exact hf y
    · rw [hsf y hy,abs_zero]
      exact mul_nonneg hA (hg0 y)
  have h1 := abs_mixedMoment_le hp h.limit (fun _ : Fin (2*m) => i) (fun _ => f)
    (fun _ => A • g) (fun _ => hg.smul_left (f := fun _ => A)) fun _ => hd
  simp only [component_smul] at h1
  rw [mixedMoment_smul μ (fun _ : Fin (2*m) => A)] at h1
  simp only [mixedMoment,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h1
  have hn (u : RealTest) : 0 ≤ ∫ ω, (ω (componentTest i u)) ^ (2*m) ∂μ.toMeasure :=
    integral_nonneg fun _ => (even_two_mul m).pow_nonneg _
  rw [abs_of_nonneg (hn f),abs_of_nonneg (mul_nonneg (by positivity) (hn g))] at h1
  have h2 := even_moment_le hs h.reflected.stationary he h.limit i g hg hg0 m
  have h3 : (∫ ω, (ω (componentTest i g)) ^ 2 ∂μ.toMeasure) =
      c * newtonPair χ χ * r ^ 5 := by
    simp only [sq]
    rw [hc g g hg hg,newtonPair_scaledWindow]
    ring
  rw [h3] at h2
  have h4 : (c * newtonPair χ χ * r ^ 5) ^ m ≤ (|c * newtonPair χ χ| * r ^ 5) ^ m := by
    refine pow_le_pow_left₀ ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) m
    exact h3 ▸ integral_nonneg fun _ => sq_nonneg _
  refine h1.trans ((mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h4
    (by positivity))) (by positivity)).trans_eq ?_)
  rw [mul_pow,mul_pow (r ^ 5),pow_mul A]
  ring

theorem ScaledLimit.hasLocalMoment (h : ScaledLimit ν s R μ) (hs : IsSpinSymmetric ν)
    (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν)
    (hn : ∀ b : SpinSpace N, ∃ c : ℝ, 0 ≤ c ∧ ∀ u v : RealTest,
      HasCompactSupport (⇑u) → HasCompactSupport (⇑v) →
      (∫ ω, ω (directionTest b u) * ω (directionTest b v) ∂μ.toMeasure) = c * newtonPair u v) :
    Wick.HasLocalMoment μ := by
  intro m
  obtain ⟨χ,hχ,hχ0,hχ1⟩ := exists_dominating_window 1
  choose c _ hc using fun i : Fin N => hn (EuclideanSpace.single i 1)
  let A (i : Fin N) := 2 * (4 * Real.exp 1 * m) ^ m * |c i * newtonPair χ χ| ^ m
  have hA (i : Fin N) : 0 ≤ A i := by positivity
  have hA' : 0 ≤ ∑ i, A i := Finset.sum_nonneg fun i _ => hA i
  refine ⟨(N : ℝ) ^ (2*m) * ∑ i, A i + 1,by positivity,?_⟩
  intro x r B hr hB f hf hsf
  have hi (i : Fin N) : (∫ ω, (ω (componentTest i (projectTest i f))) ^ (2*m) ∂μ.toMeasure) ≤
      A i * (r ^ 5 * B ^ 2) ^ m := by
    refine h.component_moment_le hs hp he (hc i) hχ hχ0 hχ1 m x hr hB _ (fun y => ?_) fun y hy => ?_
    · exact (PiLp.norm_apply_le (f y) i).trans (hf y)
    · rw [Critical.projectTest_apply,hsf y hy]
      rfl
  have hint (g : SpinTest N) : Integrable (fun ω : Field N => (ω g) ^ (2*m)) μ.toMeasure := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      (h.limit.2 (2*m) (fun _ => g)).1
  have hp (ω : Field N) : (ω f) ^ (2*m) ≤ (N : ℝ) ^ (2*m) *
      ∑ i, (ω (componentTest i (projectTest i f))) ^ (2*m) := by
    refine le_trans (le_of_eq ?_) (even_pow_sum_le _ m)
    rw [← map_sum,Critical.sum_component_project]
  have hsum : Integrable (fun ω : Field N =>
      ∑ i, (ω (componentTest i (projectTest i f))) ^ (2*m)) μ.toMeasure :=
    integrable_finsetSum _ fun i _ => hint _
  refine (integral_mono (hint f) (hsum.const_mul _) hp).trans ?_
  rw [integral_const_mul,integral_finsetSum _ fun i _ => hint _,add_mul,mul_assoc,Finset.sum_mul]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hi i)
    (by positivity)) (by positivity)

/-- All properties used by the Wick expansion hold in every normalization. -/
theorem ScaledLimit.realized (h : ScaledLimit ν s R μ) (hs : IsSpinSymmetric ν)
    (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν) {M : MomentFamily N}
    (hM : RepresentsMoments μ M)
    (hn : ∀ b : SpinSpace N, ∃ c : ℝ, 0 ≤ c ∧ ∀ u v : RealTest,
      HasCompactSupport (⇑u) → HasCompactSupport (⇑v) →
      (∫ ω, ω (directionTest b u) * ω (directionTest b v) ∂μ.toMeasure) = c * newtonPair u v) :
    Wick.Realized μ := by
  have ht (x : Point 2) {n : ℕ} (f : Fin n → SpinTest N) :
      mixedMoment μ (fun i => spatialShift x (f i)) = mixedMoment μ f :=
    mixedMoment_shift_scaled hp h.reflected.stationary h.grows h.limit hM x f
  refine ⟨Wick.momentData_of_scaled h.reflected h.limit (continuous_moment hM) ht,?_,
    spatial_cluster_scaled h.reflected h.grows h.limit ht,?_,h.hasLocalMoment hs hp he hn⟩
  · intro b n f g hf hg hF hG
    obtain ⟨c,_,hc⟩ := hn b
    exact integral_laplace_mul_prod_zero_scaled h.reflected 0 b c hc h.limit f g hf hg hF hG
  · intro f
    have hl := (h.limit.2 1 (fun _ => f)).2.2
    simp only [mixedMoment_smul_fluctuation] at hl
    simp only [mixedMoment,Fin.prod_univ_one,
      integral_fluctuation_law_zero h.reflected.stationary h.centered,mul_zero] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds

theorem ScaledLimit.isGaussian (h : ScaledLimit ν s R μ) (hs : IsSpinSymmetric ν)
    (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν) {M : MomentFamily N}
    (hM : RepresentsMoments μ M)
    (hn : ∀ b : SpinSpace N, ∃ c : ℝ, 0 ≤ c ∧ ∀ u v : RealTest,
      HasCompactSupport (⇑u) → HasCompactSupport (⇑v) →
      (∫ ω, ω (directionTest b u) * ω (directionTest b v) ∂μ.toMeasure) = c * newtonPair u v)
    (f : SpinTest N) : ProbabilityTheory.IsGaussian (μ.toMeasure.map (fun ω => ω f)) :=
  (h.realized hs hp he hM hn).isGaussian f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat
end
