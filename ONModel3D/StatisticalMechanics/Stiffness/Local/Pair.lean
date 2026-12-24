module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Single
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Reading
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Statement
import Mathlib.Tactic.Linarith

/-! The signs of two colours given an environment. They are independent, and each
has the law at its own frozen amplitudes. The covariances of local functions
and the error of a finite region are bounded by the sum over both colours of
the truncated two-point functions, continuity/scalar-variance/field.md (1)
and (2) for a fixed environment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open MeasureTheory
open Mark (Axes)
open Color (amplitude)
open scoped Classical InnerProductSpace

variable {N : ℕ+} {β s : ℝ} {E : Axes N} {v : Option (Finset Site)} {η : SpinConfiguration N}
  {A D Λ : Finset Site} {f g : Tables → ℝ} {B C : ℝ}

theorem amplitude_nonneg (u : SpinSpace N) (η : SpinConfiguration N) (x : Site) :
    0 ≤ amplitude u η x := abs_nonneg _

theorem amplitude_le_one {u : SpinSpace N} (hu : ‖u‖ = 1) (η : SpinConfiguration N) (x : Site) :
    amplitude u η x ≤ 1 := by
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [hu, norm_eq_of_mem_sphere, one_mul]

/-- The law of the signs of both colours in a region, or in infinite volume. -/
def pairLaw (β s : ℝ) (E : Axes N) (v : Option (Finset Site)) (η : SpinConfiguration N) :
    Measure Tables :=
  (single β s v (amplitude E.p η)).toMeasure.prod (single β s v (amplitude E.q η)).toMeasure

instance : IsProbabilityMeasure (pairLaw β s E v η) := by
  unfold pairLaw
  infer_instance

/-- The sum over both colours of the truncated two-point functions. -/
def pairCovariance (β s : ℝ) (E : Axes N) (η : SpinConfiguration N) (x y : Site) : ℝ :=
  Frozen.signCovariance β s (amplitude E.p η) x y + Frozen.signCovariance β s (amplitude E.q η) x y

theorem pairCovariance_nonneg (hβ : 0 ≤ β) (E : Axes N) (η : SpinConfiguration N) (x y : Site) :
    0 ≤ pairCovariance β s E η x y :=
  add_nonneg (Frozen.signCovariance_nonneg hβ (amplitude_nonneg _ _) x y)
    (Frozen.signCovariance_nonneg hβ (amplitude_nonneg _ _) x y)

theorem integral_pair (hf : Reads A f) : ∫ p, f p ∂pairLaw β s E v η =
    ∫ ω, ∫ ζ, f (ω, ζ) ∂(single β s v (amplitude E.q η)).toMeasure
      ∂(single β s v (amplitude E.p η)).toMeasure :=
  integral_prod _ (hf.integrable (pairLaw β s E v η))

theorem Reads.right (hf : Reads A f) (ω : Site → Bool) :
    DependsOn (fun ζ => f (ω, ζ)) (A : Set Site) :=
  fun ζ ζ' h => hf (ω, ζ) (ω, ζ') fun x hx => ⟨rfl, h x hx⟩

theorem Reads.left_integral (hf : Reads A f) (μ : ProbabilityMeasure (Site → Bool)) :
    DependsOn (fun ω => ∫ ζ, f (ω, ζ) ∂μ.toMeasure) (A : Set Site) :=
  fun ω ω' h => integral_congr_ae (ae_of_all _ fun ζ =>
    hf (ω, ζ) (ω', ζ) fun x hx => ⟨h x hx, rfl⟩)

theorem abs_integral_le {μ : ProbabilityMeasure (Site → Bool)} {F : (Site → Bool) → ℝ}
    (hB : ∀ ω, |F ω| ≤ B) : |∫ ω, F ω ∂μ.toMeasure| ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := μ.toMeasure) (f := F)
    (ae_of_all _ hB)
  simpa using h

/-- The error of positive exterior signs of both colours outside a region. -/
theorem abs_pair_region_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (hA : A ⊆ Λ) (hf : Reads A f)
    (hB : ∀ p, |f p| ≤ B) :
    |∫ p, f p ∂pairLaw β s E (some Λ) η - ∫ p, f p ∂pairLaw β s E none η| ≤
      B * ∑ x ∈ A, ∑ z ∈ layer Λ, pairCovariance β s E η x z := by
  let P (v : Option (Finset Site)) := single β s v (amplitude E.p η)
  let Q (v : Option (Finset Site)) := single β s v (amplitude E.q η)
  have key (a : Site → ℝ) (ha : ∀ x, 0 ≤ a x) {F : (Site → Bool) → ℝ}
      (hF : DependsOn F (A : Set Site)) (hFB : ∀ ω, |F ω| ≤ B) :
      |∫ ω, F ω ∂(single β s (some Λ) a).toMeasure - ∫ ω, F ω ∂(single β s none a).toMeasure| ≤
        B * ∑ x ∈ A, ∑ z ∈ layer Λ, Frozen.signCovariance β s a x z := by
    rw [integral_some _ _ _ _ (continuous_local hF)]
    exact abs_plus_sub_state_le (Frozen.bond_nonneg hβ ha) (Frozen.site_nonneg hs ha) hA hF hFB
  rw [integral_pair hf, integral_pair hf]
  have h1 := key (amplitude E.p η) (amplitude_nonneg _ _) (hf.left_integral (Q none))
    fun ω => abs_integral_le fun ζ => hB (ω, ζ)
  have hc (v : Option (Finset Site)) :
      Continuous fun ω => ∫ ζ, f (ω, ζ) ∂(Q v).toMeasure := continuous_local (hf.left_integral _)
  have h2 : |∫ ω, ∫ ζ, f (ω, ζ) ∂(Q (some Λ)).toMeasure ∂(P (some Λ)).toMeasure -
      ∫ ω, ∫ ζ, f (ω, ζ) ∂(Q none).toMeasure ∂(P (some Λ)).toMeasure| ≤
        B * ∑ x ∈ A, ∑ z ∈ layer Λ, Frozen.signCovariance β s (amplitude E.q η) x z := by
    rw [← integral_sub (Frozen.integral_test _ (hc _)) (Frozen.integral_test _ (hc _))]
    exact abs_integral_le fun ω => key (amplitude E.q η) (amplitude_nonneg _ _) (hf.right ω)
      fun ζ => hB (ω, ζ)
  refine (abs_sub_le _ _ _).trans ((add_le_add h2 h1).trans_eq ?_)
  simp only [pairCovariance, Finset.sum_add_distrib]
  ring

/-- The covariance of two local functions of the signs given the environment. -/
theorem abs_pair_cov_le (hβ : 0 ≤ β) (hf : Reads A f) (hB : ∀ p, |f p| ≤ B)
    (hg : Reads D g) (hC : ∀ p, |g p| ≤ C) :
    |∫ p, f p * g p ∂pairLaw β s E none η -
      (∫ p, f p ∂pairLaw β s E none η) * ∫ p, g p ∂pairLaw β s E none η| ≤
        B * C * ∑ x ∈ A, ∑ y ∈ D, pairCovariance β s E η x y := by
  let P := single β s none (amplitude E.p η)
  let Q := single β s none (amplitude E.q η)
  let F (ω : Site → Bool) := ∫ ζ, f (ω, ζ) ∂Q.toMeasure
  let G (ω : Site → Bool) := ∫ ζ, g (ω, ζ) ∂Q.toMeasure
  have key (a : Site → ℝ) (ha : ∀ x, 0 ≤ a x) {F G : (Site → Bool) → ℝ}
      (hF : DependsOn F (A : Set Site)) (hFB : ∀ ω, |F ω| ≤ B)
      (hG : DependsOn G (D : Set Site)) (hGC : ∀ ω, |G ω| ≤ C) :
      |∫ ω, F ω * G ω ∂(single β s none a).toMeasure -
        (∫ ω, F ω ∂(single β s none a).toMeasure) * ∫ ω, G ω ∂(single β s none a).toMeasure| ≤
        B * C * ∑ x ∈ A, ∑ z ∈ D, Frozen.signCovariance β s a x z :=
    abs_state_cov_le (Frozen.bond_nonneg hβ ha) _ hF hFB hG hGC
  have hfg : Reads (A ∪ D) fun p => f p * g p :=
    (hf.mono Finset.subset_union_left).map₂ (hg.mono Finset.subset_union_right) (· * ·)
  rw [integral_pair hfg, integral_pair hf, integral_pair hg]
  have h1 := key (amplitude E.p η) (amplitude_nonneg _ _) (hf.left_integral Q)
    (fun ω => abs_integral_le fun ζ => hB (ω, ζ)) (hg.left_integral Q)
    (fun ω => abs_integral_le fun ζ => hC (ω, ζ))
  have cF : Continuous F := continuous_local (hf.left_integral _)
  have cG : Continuous G := continuous_local (hg.left_integral _)
  have cH : Continuous fun ω => F ω * G ω := cF.mul cG
  have cFG : Continuous fun ω => ∫ ζ, f (ω, ζ) * g (ω, ζ) ∂Q.toMeasure :=
    continuous_local (hfg.left_integral Q)
  have h2 : |∫ ω, ∫ ζ, f (ω, ζ) * g (ω, ζ) ∂Q.toMeasure ∂P.toMeasure -
      ∫ ω, F ω * G ω ∂P.toMeasure| ≤
        B * C * ∑ x ∈ A, ∑ z ∈ D, Frozen.signCovariance β s (amplitude E.q η) x z := by
    rw [← integral_sub (Frozen.integral_test _ cFG) (Frozen.integral_test _ cH)]
    exact abs_integral_le fun ω => key (amplitude E.q η) (amplitude_nonneg _ _) (hf.right ω)
      (fun ζ => hB (ω, ζ)) (hg.right ω) fun ζ => hC (ω, ζ)
  refine (abs_sub_le _ _ _).trans ((add_le_add h2 h1).trans_eq ?_)
  simp only [pairCovariance, Finset.sum_add_distrib]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
