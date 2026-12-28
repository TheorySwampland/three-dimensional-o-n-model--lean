module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Critical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An integrable common envelope for two overlapping tables in a finite free box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos boxSum_pos)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites)
open Thermal.Dose (arm)
open Thermal.Reheat (Growth)
open Window.Prediction (Profile magnetic_sq)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {D C ν η c d M : ℝ}
    {B : ℕ} {Λ S : Finset Site} {y : Site}

/-- Transfer to the box-sum susceptibility of the critical free state. -/
theorem normalized (hμ : IsFreeBoundaryState betaChi μ) (hD : 1 ≤ D)
    (h : Profile (fun t => D * Window.Prediction.magnetic μ t) C ν)
    (ha : ∀ t, arm betaChi (box t) 0 ≤ D * Window.Prediction.magnetic μ t)
    (hm : 0 < M) (hr : 1 ≤ B) (hv : move y (box (20*B)) ⊆ Λ)
    {I : Type} [Fintype I] (A : Channel ↥Λ I) (hA : ∀ i, 0 ≤ A.amp i)
    (he : ∀ u, A.price u ≤ M / boxSum μ B) (i j : Fin 2) (x z : ↥Λ)
    (hx : x.val ∈ move y (box (7*B))) (hz : z.val ∈ move y (box (7*B))) :
    A.moment (freeGraph betaChi_pos.le Λ) (observedSites Λ S) i j x z 2 ≤
      pairCost C ν (M*D^2) * D^4 * kernel ν B S x.val z.val *
        (boxSum μ B / (B:ℝ)^3)^2 := by
  have hd := zero_lt_one.trans_le hD
  have hg (t : ℕ) : boxSum μ t ≤ ((t:ℝ)+1)^3 * (D * Window.Prediction.magnetic μ t)^2 := by
    rw [Window.Prediction.volume hμ]
    exact le_mul_of_one_le_left (boxSum_pos hμ t).le (one_le_pow₀ hD)
  have he' (u) : A.price u ≤ M*D^2 / (((B:ℝ)+1)^3 * (D * Window.Prediction.magnetic μ B)^2) := by
    rw [Window.Prediction.volume hμ, mul_comm (D^2)]
    exact (he u).trans_eq (mul_div_mul_right _ _ (pow_ne_zero 2 hd.ne')).symm
  refine (pair (S := S) hμ h ha hg A hA (by positivity) he' hr hv i j x z hx hz).trans ?_
  have hc := pairCost_pos h.one ν (M*D^2)
  have hk := kernel_nonneg ν B S x.val z.val
  have hp : 0 < (B:ℝ) := Nat.cast_pos.mpr hr
  have hq := boxSum_pos hμ B
  have hb : Window.Prediction.magnetic μ B ^ 2 ≤ boxSum μ B / (B:ℝ)^3 := by
    rw [magnetic_sq hμ]
    exact div_le_div_of_nonneg_left hq.le (by positivity)
      (pow_le_pow_left₀ hp.le (le_add_of_nonneg_right zero_le_one) _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hb 2)
    (by positivity : 0 ≤ pairCost C ν (M*D^2) * D^4 * kernel ν B S x.val z.val))
  exact le_of_eq (by ring)

/-- The majorant is fixed before any choice of masks, amplitudes,
indices or finite report alphabet. The bound includes the diagonal,
and the same exponent works for every price and rectangle count. -/
theorem uniform_profile (hμ : IsFreeBoundaryState betaChi μ) (hD : 1 ≤ D)
    (h : Profile (fun t => D * Window.Prediction.magnetic μ t) C ν)
    (ha : ∀ t, arm betaChi (box t) 0 ≤ D * Window.Prediction.magnetic μ t) (hm : 0 < M)
    (k : ℕ) :
    ∃ F : ℝ, 0 < F ∧ ∀ {B : ℕ}, 1 ≤ B → ∀ (y : Site) (Λ : Finset Site),
      move y (box (20*B)) ⊆ Λ → ∀ R : Finset (Site × Site), R.card ≤ k →
      ∃ K : Site → Site → ℝ, (∀ x z, 0 ≤ K x z) ∧
        (∑ x ∈ move y (box (7*B)), ∑ z ∈ move y (box (7*B)), K x z ^ exponent ν) ≤
          F*(B:ℝ)^6 ∧
        ∀ {I : Type} [Fintype I] (A : Channel ↥Λ I), (∀ i, 0 ≤ A.amp i) →
          (∀ u, A.price u ≤ M / boxSum μ B) → ∀ i j (x z : ↥Λ),
          x.val ∈ move y (box (7*B)) → z.val ∈ move y (box (7*B)) →
          A.moment (freeGraph betaChi_pos.le Λ) (observedSites Λ (R.biUnion rect))
            i j x z 2 ≤ K x.val z.val * (boxSum μ B / (B:ℝ)^3)^2 := by
  let L := pairCost C ν (M*D^2) * D^4
  have hl := zero_lt_one.trans_le hD
  have hL : 0 < L := mul_pos (pairCost_pos h.one ..) (by positivity)
  have ht := cost_pos h.lower h.upper k
  refine ⟨L ^ exponent ν * cost ν k, by positivity, ?_⟩
  intro B hr y Λ hv R hk
  let S := R.biUnion rect
  refine ⟨fun x z => L * kernel ν B S x z,
    fun x z => mul_nonneg hL.le (kernel_nonneg ..),?_,?_⟩
  · have hu (x z : Site) : (L * kernel ν B S x z) ^ exponent ν =
        L ^ exponent ν * kernel ν B S x z ^ exponent ν :=
      Real.mul_rpow hL.le (kernel_nonneg ..)
    simp_rw [hu,← mul_sum]
    rw [mul_assoc (L ^ exponent ν)]
    exact mul_le_mul_of_nonneg_left
      (kernel_sum hr h.lower h.upper (c := y) (Finset.Subset.refl _) hk) (by positivity)
  intro I hI A hA he i j x z hx hz
  exact normalized hμ hD h ha hm hr hv A hA he i j x z hx hz

/-- A uniform exponent for arbitrary repeated-site two-colour Gaussian
reports in a finite free box, given any union of at most 7³ rectangular
sets of exact spins. -/
theorem uniform (hμ : IsFreeBoundaryState betaChi μ) (ht : Current.BoundedTwist)
    (hη : 0 < η) (hc : 0 < c) (hg : Growth η c d) (hm : 0 < M) :
    ∃ γ F : ℝ, 1 < γ ∧ 0 < F ∧ ∀ {B : ℕ}, 1 ≤ B → ∀ (y : Site) (Λ : Finset Site),
      move y (box (20*B)) ⊆ Λ → ∀ R : Finset (Site × Site), R.card ≤ 343 →
      ∃ K : Site → Site → ℝ, (∀ x z, 0 ≤ K x z) ∧
        (∑ x ∈ move y (box (7*B)), ∑ z ∈ move y (box (7*B)), K x z ^ γ) ≤
          F*(B:ℝ)^6 ∧
        ∀ {I : Type} [Fintype I] (A : Channel ↥Λ I), (∀ i, 0 ≤ A.amp i) →
          (∀ u, A.price u ≤ M / boxSum μ B) → ∀ i j (x z : ↥Λ),
          x.val ∈ move y (box (7*B)) → z.val ∈ move y (box (7*B)) →
          A.moment (freeGraph betaChi_pos.le Λ) (observedSites Λ (R.biUnion rect))
            i j x z 2 ≤ K x.val z.val * (boxSum μ B / (B:ℝ)^3)^2 := by
  obtain ⟨D,C,ν,hD,h,ha⟩ := Window.Prediction.exists_profile hμ
    (Window.Prediction.one_arm hμ ht) hη hc hg
  obtain ⟨F,hF,hK⟩ := uniform_profile hμ hD h ha hm 343
  exact ⟨exponent ν,F,exponent_gt h.lower h.upper,hF,hK⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap
