module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Quadratic

/-!
# Covariance positivity of each tilted spin law
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price

open Filter MeasureTheory ProbabilityTheory
open Gaussian (Table law likelihood)
open scoped Topology

variable {I : Type} [Fintype I] {K : Set ℝ} {F G : ℝ → Table I → ℝ} {a b t : ℝ}

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

namespace Experiment

variable (P : Experiment Ω I) {U : Ω → ℝ}

open Matrix

def point (t : ℝ) (z : Table I) (i : I) := P.read (P.column i) t z

def pair (t : ℝ) (z : Table I) : Matrix I I ℝ :=
  Matrix.of fun i j => P.read (P.attach (P.column i) j) t z

def fluctuation (t : ℝ) (z : Table I) (i : I) (ω : Ω) :=
  P.column i ω - P.point t z i / P.mass t z

theorem centered_entry (t : ℝ) (z : Table I) (i j : I) :
    centered (P.mass t z) (P.point t z) (P.pair t z) i j =
    ∫ ω, P.fluctuation t z i ω * P.fluctuation t z j ω * P.weight t z ω
      ∂P.prior.toMeasure := by
  let x := P.point t z i / P.mass t z
  let y := P.point t z j / P.mass t z
  have he (ω : Ω) :
      P.fluctuation t z i ω * P.fluctuation t z j ω * P.weight t z ω =
      (P.attach (P.column i) j ω * P.weight t z ω - x * (P.column j ω * P.weight t z ω)) -
      y * (P.column i ω * P.weight t z ω - x * P.weight t z ω) := by
    unfold fluctuation attach x y
    ring
  have h₁ := P.read_integrable (P.continuous_attach (P.continuous_column i) j) t z
  have h₂ := P.read_integrable (P.continuous_column j) t z
  have h₃ := P.read_integrable (P.continuous_column i) t z
  have h₄ : Integrable (P.weight t z) P.prior.toMeasure :=
    (P.continuous_weight t z).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [he]
  rw [integral_sub (h₁.sub' (h₂.const_mul x)) ((h₃.sub' (h₄.const_mul x)).const_mul y),
    integral_sub h₁ (h₂.const_mul x), integral_const_mul, integral_const_mul,
    integral_sub h₃ (h₄.const_mul x), integral_const_mul, ← P.mass_eq]
  change P.pair t z i j - P.point t z i * P.point t z j / P.mass t z =
    (P.pair t z i j - x * P.point t z j) -
      y * (P.point t z i - x * P.mass t z)
  have hp := P.mass_pos t z
  unfold x y
  field_simp
  ring

theorem positive (t : ℝ) (z : Table I) :
    (centered (P.mass t z) (P.point t z) (P.pair t z)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · apply isHermitian_iff_isSymm.mpr
    ext i j
    rw [transpose_apply,P.centered_entry,P.centered_entry]
    exact integral_congr_ae (.of_forall fun ω => by dsimp only; rw [mul_comm (P.fluctuation t z j ω)])
  · let f (i j : I) (ω : Ω) := x i * (P.fluctuation t z i ω *
      P.fluctuation t z j ω * P.weight t z ω * x j)
    have hf (i : I) : Continuous (P.fluctuation t z i) :=
      (P.continuous_column i).sub continuous_const
    have hi (i j : I) : Integrable (f i j) P.prior.toMeasure :=
      (continuous_const.mul ((((hf i).mul (hf j)).mul
        (P.continuous_weight t z)).mul continuous_const)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    have he (ω : Ω) : (∑ i, ∑ j, f i j ω) =
        (∑ i, x i * P.fluctuation t z i ω)^2 * P.weight t z ω := by
      rw [sq]
      simp only [Finset.sum_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      unfold f
      ring
    rw [star_trivial]
    simp only [dotProduct,mulVec,P.centered_entry,Finset.mul_sum,← integral_mul_const,
      ← integral_const_mul]
    change 0 ≤ ∑ i, ∑ j, ∫ ω, f i j ω ∂P.prior.toMeasure
    have hm (i : I) : ∑ j, (∫ ω, f i j ω ∂P.prior.toMeasure) =
        ∫ ω, ∑ j, f i j ω ∂P.prior.toMeasure :=
      (integral_finsetSum _ fun j _ => hi i j).symm
    simp_rw [hm]
    rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
    refine integral_nonneg fun ω => ?_
    rw [he]
    exact mul_nonneg (sq_nonneg _) (Gaussian.likelihood_pos _ _).le

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price
end
