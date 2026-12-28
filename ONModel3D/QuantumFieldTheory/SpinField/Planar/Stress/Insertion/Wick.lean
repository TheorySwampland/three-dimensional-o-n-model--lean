module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Wick.Estimate

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff

open Scaling NonGaussian NonGaussian.Pairing
open QFTInfra.Field.CorrelationFunction

namespace Insertion

/-! The signed six-pair field and its limit are bounded by a product of
magnetic singularities independent of the splitting width. Only the
center exclusion depends on the auxiliary radial scale. -/

open Radial
open Scaling.Collision (powerKernel)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)} {n : ℕ} {r : ℝ}


theorem split_ordered_of_limit
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ)) (n : ℕ) (A : Tensor)
    (hlim : ∃ c : ℝ, Tendsto (profile G Δ B A A) (𝓝[>] 0) (𝓝 c)) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → r * ε < δ →
      ∀ (x : Point 2) (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
        (∀ i, 2 ≤ r * radius (y i - x)) →
        |splitStress G Δ B ε A x (.inl ∘ l) y| ≤ C * r^3 * orderedWeight Δ x y := by
  obtain ⟨c, hlim⟩ := hlim
  have hs : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa only [one_mul] using tendsto_width_square (r := 1) one_pos
  have hl := ((hlim.comp hs).sqrt.mul_const (Wick.count n)).eventually_lt_const (lt_add_one _)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hsmall.and hl)
  have ht := Wick.count_pos n
  refine ⟨Real.sqrt c * Wick.count n + 1, by positivity, δ, hδ, ?_⟩
  intro r hr ε hε he x l y hy hd
  obtain ⟨h₁, h₂⟩ := hu (show r * ε ∈ Set.Ioo 0 δ from ⟨mul_pos hr hε, he⟩)
  exact (Wick.split_profile hν hS h hG hc B A hr hε h₁ x l y hy hd).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂.le (pow_nonneg hr.le 3))
      (orderedWeight_nonneg _ _ _))

theorem split_ordered (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ)) (hs : HasPointSplitting G Δ B)
    (n : ℕ) (A : Tensor) (hA : A.IsSymm) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → r * ε < δ →
      ∀ (x : Point 2) (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
        (∀ i, 2 ≤ r * radius (y i - x)) →
        |splitStress G Δ B ε A x (.inl ∘ l) y| ≤ C * r^3 * orderedWeight Δ x y :=
  split_ordered_of_limit hν hS h hG hc n A ⟨_, profile_tendsto hs hA A⟩

theorem ordered (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ)) (hs : HasPointSplitting G Δ B)
    (n : ℕ) (A : Tensor) (hA : A.IsSymm) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r →
      ∀ (x : Point 2) (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
        (∀ i, 2 ≤ r * radius (y i - x)) →
        |G (n + 1) (Fin.cons (.inr A) (.inl ∘ l)) (Fin.cons x y)| ≤
          C * r^3 * orderedWeight Δ x y := by
  obtain ⟨C, hC, δ, hδ, hu⟩ := split_ordered hν hS h hG hc hs n A hA
  refine ⟨C, hC, ?_⟩
  intro r hr x l y hy hd
  have hi : Function.Injective (Fin.cons x y) := by
    refine Fin.cons_injective_iff.mpr ⟨?_, hy⟩
    rintro ⟨i, rfl⟩
    have hi := hd i
    norm_num [radius] at hi
  refine le_of_tendsto (hs n (.inl ∘ l) y x hi A hA).abs ?_
  filter_upwards [self_mem_nhdsWithin,
    ((tendsto_width hr).mono_right nhdsWithin_le_nhds).eventually_lt_const hδ] with ε hε he
  exact hu r hr ε hε he x l y hy hd

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
