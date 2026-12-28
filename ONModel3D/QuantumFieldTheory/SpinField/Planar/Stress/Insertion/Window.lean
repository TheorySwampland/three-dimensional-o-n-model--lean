module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Wick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Bound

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

/-! Pass the ordered bounds to variable polarizations and arbitrary vector
tests. The threshold for the relative width is uniform in the positions. -/

open Radial
open Scaling.Collision (powerKernel)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)} {n : ℕ} {r : ℝ}

variable {A : Point 2 → Tensor} {f : Fin n → SpinTest 2}

/-- Only four-point profiles of symmetric tensors are required to
control the finite-width magnetic integrand. -/
def ProfilesConverge (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) : Prop :=
  ∀ A : Tensor, A.IsSymm → ∃ c : ℝ, Tendsto (profile G Δ B A A) (𝓝[>] 0) (𝓝 c)

theorem profiles_of_splitting (hs : HasPointSplitting G Δ B) : ProfilesConverge G Δ B :=
  fun A ha => ⟨_, profile_tendsto hs ha A⟩

/-- Constants can be chosen before the color word, width, or positions. -/
theorem window_ordered (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ)) (hp : ProfilesConverge G Δ B)
    (n : ℕ) (hA : IsWindow A) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → r * ε < δ →
      ∀ x ∈ tsupport A, ∀ (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
        (∀ i, 2 ≤ r * radius (y i - x)) →
        |splitStress G Δ B ε (A x) x (.inl ∘ l) y| ≤ C * r^3 * orderedWeight Δ x y := by
  choose C hC δ hδ hu using fun k =>
    split_ordered_of_limit hν hS h hG hc n (pair k) (hp _ (pair_symm k))
  have hab (k : Fin 3 × Fin 3) := (show IsCompact (tsupport A) from hA.1)
    |>.exists_bound_of_continuousOn ((hA.continuous_entry k.1 k.2).div_const 2).continuousOn
  choose M hM using hab
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  let D := ∑ k, |M k| * C k
  have hD : 0 ≤ D := Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hC k).le

  refine ⟨D+1, by positivity, δ k₀, hδ _, ?_⟩
  intro r hr ε hε he x hx l y hy hd
  have hw := orderedWeight_nonneg Δ x y
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg hr.le 3)) hw)
  unfold D
  rw [Finset.sum_mul, Finset.sum_mul]
  change |splitLinear G Δ B ε x (.inl ∘ l) y (A x)| ≤ _
  rw [← sum_pair (A x) (hA.2.1 x), map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro k hk
  have hh := hu k r hr ε hε (he.trans_le (hk₀ k hk)) x l y hy hd
  rw [map_smul, smul_eq_mul, abs_mul]
  have hm : |A x k.1 k.2 / 2| ≤ |M k| := (hM k x hx).trans (le_abs_self _)
  exact (mul_le_mul hm hh (abs_nonneg _) (abs_nonneg _)).trans_eq (by ring)

/-- The same estimate for the complete, color-summed density. -/
theorem density_ordered (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ)) (hp : ProfilesConverge G Δ B)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → r * ε < δ →
      ∀ p ∈ testSupport f A, Function.Injective p.2 →
        (∀ i, 2 ≤ r * radius (p.2 i - p.1)) →
        |splitDensity G Δ B f A ε p| ≤ C * r^3 * orderedWeight Δ p.1 p.2 := by
  obtain ⟨C, hC, δ, hδ, hu⟩ := window_ordered hν hS h hG hc hp n hA
  have hb (l : Fin n → Fin 2) : ∃ M : ℝ, ∀ p ∈ testSupport f A,
      ‖∏ i, f i (p.2 i) (l i)‖ ≤ M := by
    have ht : Continuous fun p : Point 2 × Config 2 n => ∏ i, f i (p.2 i) (l i) := by fun_prop
    exact (testSupport_compact hf hA).exists_bound_of_continuousOn ht.continuousOn
  choose M hM using hb
  let D := ∑ l, C * |M l|
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => mul_nonneg hC.le (abs_nonneg _)
  refine ⟨D+1, by positivity, δ, hδ, ?_⟩

  intro r hr ε hε he p hmem hy hd
  have hw := orderedWeight_nonneg Δ p.1 p.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg hr.le 3)) hw)
  unfold D splitDensity spinTestDensity
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro l _
  rw [abs_mul]
  have hh := hu r hr ε hε he p.1 hmem.1 l p.2 hy hd
  have hm : |∏ i, f i (p.2 i) (l i)| ≤ |M l| := (hM l p hmem).trans (le_abs_self _)
  exact (mul_le_mul hh hm (abs_nonneg _) (by positivity)).trans_eq (by ring)

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
