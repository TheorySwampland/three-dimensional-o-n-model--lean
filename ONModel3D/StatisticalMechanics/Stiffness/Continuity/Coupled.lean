module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Bump
public import MaximalCorrelation.Transfer

/-! Reflected covariances of finite combinations of plane translates. The
kernel of the reflected pairing advances by one normal step with each move
of the mirror, so complex quadratic forms of the kernel are read by real
observables on one side of the mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (Configuration IsLocalL2 IsReflectionPositiveState)
open scoped ComplexConjugate

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}

/-- Two families of observables on one side of a mirror whose reflected
covariance is a translate of the kernel `c`. -/
structure Coupled (F : Frame) (μ : Measure (Configuration S)) (c : Site → ℝ) (x : Site)
    (X Y : Site → Configuration S → ℝ) : Prop where
  left : ∀ z, F.normal.ht z = 0 → ∃ A : Set Site, A.Finite ∧ A ⊆ {y | 0 ≤ F.normal.ht y} ∧
    IsLocalL2 μ A (X z)
  right : ∀ z, F.normal.ht z = 0 → ∃ A : Set Site, A.Finite ∧ A ⊆ {y | 0 ≤ F.normal.ht y} ∧
    IsLocalL2 μ A (Y z)
  cross : ∀ z z', F.normal.ht z = 0 → F.normal.ht z' = 0 → ∀ j : ℕ,
    covariance (X z) (fun ω => Y z' (ω ∘ F.normal.mirror (0 - j))) μ =
      c (z - z' + (x + j • F.normal.v))

/-- A real combination over the support of the bump. -/
def combine (F : Frame) (N : ℕ) (f : ℕ × ℕ → ℝ) (X : Site → Configuration S → ℝ) :
    Configuration S → ℝ := ∑ p ∈ Frame.index N, f p • X (F.site p)

theorem combine_local {F : Frame} {X : Site → Configuration S → ℝ}
    (h : ∀ z, F.normal.ht z = 0 → ∃ A : Set Site, A.Finite ∧ A ⊆ {y | 0 ≤ F.normal.ht y} ∧
      IsLocalL2 μ A (X z)) (N : ℕ) (f : ℕ × ℕ → ℝ) :
    ∃ A : Set Site, A.Finite ∧ A ⊆ {y | 0 ≤ F.normal.ht y} ∧ IsLocalL2 μ A (combine F N f X) := by
  choose! A h1 h2 h3 using h
  refine ⟨⋃ p ∈ Frame.index N, A (F.site p),?_,?_,?_⟩
  · exact (Frame.index N).finite_toSet.biUnion fun p _ => h1 _ (F.ht_site p)
  · exact Set.iUnion₂_subset fun p _ => h2 _ (F.ht_site p)
  · refine IsLocalL2.sum fun p hp => ((h3 _ (F.ht_site p)).mono ?_).smul (f p)
    exact Set.subset_biUnion_of_mem (u := fun p => A (F.site p)) hp

namespace Coupled

variable {F : Frame} {c : Site → ℝ} {x : Site} {X Y : Site → Configuration S → ℝ}
  [IsFiniteMeasure μ]

theorem pair_combine (h : Coupled F μ c x X Y) (hμ : IsReflectionPositiveState μ) (N : ℕ)
    (f g : ℕ × ℕ → ℝ) (j : ℕ) :
    F.normal.pair μ 0 (combine F N f X) (combine F N g Y) j =
      ∑ p ∈ Frame.index N, ∑ q ∈ Frame.index N,
        f p * g q * c (F.site p - F.site q + (x + j • F.normal.v)) := by
  have hθ := F.normal.mirror_preserving hμ (0 - j)
  have hX (p : ℕ × ℕ) : MemLp (X (F.site p)) 2 μ := by
    obtain ⟨_,_,_,hA⟩ := h.left _ (F.ht_site p)
    exact hA.memLp
  have hY (p : ℕ × ℕ) : MemLp (fun ω => Y (F.site p) (ω ∘ F.normal.mirror (0 - j))) 2 μ := by
    obtain ⟨_,_,_,hA⟩ := h.right _ (F.ht_site p)
    exact hA.memLp.comp_measurePreserving hθ
  have he : (fun ω : Configuration S => combine F N g Y (ω ∘ F.normal.mirror (0 - j))) =
      ∑ q ∈ Frame.index N, g q • fun ω => Y (F.site q) (ω ∘ F.normal.mirror (0 - j)) := by
    funext ω
    simp [combine]
  rw [QFTInfra.LatticeMaximalCorrelation.Normal.pair,he,combine,
    covariance_sum_sum' (fun p _ => (hX p).const_smul _) (fun q _ => (hY q).const_smul _)]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [covariance_smul_left,covariance_smul_right,h.cross _ _ (F.ht_site p) (F.ht_site q)]
  ring

end Coupled

/-- Split a complex quadratic form into its real parts. -/
theorem sum_complex {ι : Type*} (s : Finset ι) (g : ι → ℂ) (M : ι → ι → ℝ) :
    ∑ p ∈ s, ∑ q ∈ s, g p * conj (g q) * (M p q : ℂ) =
      ((∑ p ∈ s, ∑ q ∈ s, (g p).re * (g q).re * M p q : ℝ) : ℂ) +
        ((∑ p ∈ s, ∑ q ∈ s, (g p).im * (g q).im * M p q : ℝ) : ℂ) +
      Complex.I * (((∑ p ∈ s, ∑ q ∈ s, (g p).im * (g q).re * M p q : ℝ) : ℂ) -
        ((∑ p ∈ s, ∑ q ∈ s, (g p).re * (g q).im * M p q : ℝ) : ℂ)) := by
  push_cast
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  apply Complex.ext <;> simp <;> ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
