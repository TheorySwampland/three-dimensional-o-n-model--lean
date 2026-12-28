module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Single.Polar

/-!
# A moving test tensor in the Ward integral

For separated configurations, the split word is linear in the
moving tensor. Uniform convergence on the nine elementary matrices
therefore suffices for continuous test tensors on a compact set.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.StressAction

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory Filter QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff
open Fixed.Shell.Visitor (labels)
open Insertion.Radial (Index coefficient color)
open Multiple.Expansion.Compact (packed)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {k m n : ℕ}

namespace Uniform

variable {L : Set (Point 2)}

theorem weighted {f w : Point 2 → ℝ} {F : ℝ → Point 2 → ℝ}
    (hL : IsCompact L) (hw : Continuous w) (hf : TendstoUniformlyOn F f (𝓝[>] 0) L) :
    TendstoUniformlyOn (fun t x => w x * F t x) (fun x => w x * f x)
      (𝓝[>] 0) L := by
  obtain ⟨M,hM⟩ := hL.exists_bound_of_continuousOn hw.continuousOn
  refine Metric.tendstoUniformlyOn_iff.mpr fun d hd => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf (d / (|M|+1)) (by positivity)] with t ht x hx
  specialize ht x hx
  rw [dist_eq_norm] at ht
  rw [dist_eq_norm,← mul_sub,norm_mul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    ((hM x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
    (norm_nonneg _)) ?_
  rw [mul_comm]
  exact (lt_div_iff₀ (by positivity)).mp ht

theorem three {F : Fin 3 → ℝ → Point 2 → ℝ} {f : Fin 3 → Point 2 → ℝ}
    (hf : ∀ i, TendstoUniformlyOn (F i) (f i) (𝓝[>] 0) L) :
    TendstoUniformlyOn (fun t x => ∑ i, F i t x) (fun x => ∑ i, f i x) (𝓝[>] 0) L := by
  simp only [Fin.sum_univ_three]
  exact ((hf 0).add (hf 1)).add (hf 2)

theorem expansion {f : Tensor → ℝ} (hf : IsLinearMap ℝ f) (D : Tensor) :
    f D = ∑ i, ∑ j, D i j * f (Matrix.single i j 1) := by
  let U : Tensor →ₗ[ℝ] ℝ := IsLinearMap.mk' f hf
  have he (i j : Fin 3) : Matrix.single i j (D i j) =
      D i j • (Matrix.single i j 1 : Tensor) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have ha := congrArg U (Matrix.matrix_eq_sum_single D)
  simp only [he, map_sum, map_smul, smul_eq_mul] at ha
  exact ha

theorem moving (F : ℝ → Point 2 → Tensor → ℝ) (f : Point 2 → Tensor → ℝ)
    (hf : ∀ A, TendstoUniformlyOn (fun t x => F t x A) (fun x => f x A) (𝓝[>] 0) L)
    (hl : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ L, IsLinearMap ℝ (F t x))
    {D : Point 2 → Tensor} (hL : IsCompact L) (hD : Continuous D) :
    TendstoUniformlyOn (fun t x => F t x (D x)) (fun x => f x (D x)) (𝓝[>] 0) L := by
  let P (i j : Fin 3) (t : ℝ) (x : Point 2) := D x i j * F t x (Matrix.single i j 1)
  let p (i j : Fin 3) (x : Point 2) := D x i j * f x (Matrix.single i j 1)
  have hp (i j : Fin 3) : TendstoUniformlyOn (P i j) (p i j) (𝓝[>] 0) L :=
    weighted hL (hD.matrix_elem i j) (hf (Matrix.single i j 1))
  have hs := three (fun i => three (hp i))
  have hu : TendstoUniformlyOn (fun t x => F t x (D x))
      (fun x => ∑ i, ∑ j, p i j x) (𝓝[>] 0) L :=
    hs.congr (hl.mono fun t ht x hx => (expansion (ht x hx) (D x)).symm)
  exact hu.congr_right fun x hx =>
    tendsto_nhds_unique (hu.tendsto_at hx) ((hf (D x)).tendsto_at hx)

theorem pair_linear (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (A : Tensor) (l : Fin n → Fin 2)
    {y : Config 2 (n+1)} {t : ℝ} {x : Point 2}
    (hi : ∀ i : Index, Function.Injective (Fin.cons x (pairPoints t y i))) :
    IsLinearMap ℝ (fun D => pairWord K Δ B t A l y D x) := by
  have he (i : Index) := Shear.Single.head_linear hν hS h B (.inl ∘ labels l i) (hi i)
  constructor
  · intro D E
    simp only [pairWord, word, Shear.Single.ordered_head, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(he i).map_add, mul_add]
  · intro c D
    simp only [pairWord, word, Shear.Single.ordered_head, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(he i).map_smul, smul_eq_mul, mul_left_comm]

end Uniform

/-- Compact uniform splitting with a continuous tensor at the moving point. -/
theorem pairWord_uniform_moving (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (A : Tensor) (hA : A.IsSymm) (l : Fin n → Fin 2) (y : Config 2 (n+1))
    (D : Point 2 → Tensor) {L : Set (Point 2)} (hL : IsCompact L)
    (hi : ∀ x ∈ L, Function.Injective (Fin.cons x y)) (hD : Continuous D) :
    TendstoUniformlyOn (fun t x => pairWord K Δ B t A l y (D x) x)
      (fun x => double (Multiple.kernel ν z Δ B) A l y (D x) x) (𝓝[>] 0) L := by
  refine Uniform.moving (fun t x E => pairWord K Δ B t A l y E x)
    (fun x E => double (Multiple.kernel ν z Δ B) A l y E x)
    (fun E => pairWord_uniform hν hS h ht B A hA l y E hL hi) ?_ hL hD
  filter_upwards [Uniform.pair_distinct hL hi] with t hp x hx
  exact Uniform.pair_linear hν hS h B A l (hp x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.StressAction
end
