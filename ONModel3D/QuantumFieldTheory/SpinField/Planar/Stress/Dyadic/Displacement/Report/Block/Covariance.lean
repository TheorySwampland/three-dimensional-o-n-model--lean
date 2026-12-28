module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Overlap

/-!
# The overlap energy as a sum of squares of covariances
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Block

open Matrix MeasureTheory
open Gaussian (Table Frame)

variable {I J : Type} [Fintype I] [Fintype J]

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S U : Ω → Table I}

def row (μ : Measure Ω) (S U : Ω → Table I) (i j : I) :=
  ∫ ω, S ω i * U ω j ∂μ

omit [SecondCountableTopology Ω] [Fintype I] in
theorem row_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hS : Continuous S) (hU : Continuous U) (i j : I) :
    Integrable (fun ω => S ω i * U ω j) μ :=
  (((continuous_apply i).comp hS).mul ((continuous_apply j).comp hU))
    |>.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem overlap_row (μ : Measure Ω) [IsProbabilityMeasure μ] (hS : Continuous S) :
    (∫ p, Gaussian.overlap S p ^ 2 ∂μ.prod μ) =
      ∑ i, ∑ j, row μ S S i j ^ 2 := by
  let g (i j : I) (ω : Ω) := S ω i * S ω j
  let h (i j : I) (p : Ω × Ω) := g i j p.1 * g i j p.2
  have hi (i j : I) : Integrable (h i j) (μ.prod μ) := by
    have hg : Continuous (g i j) :=
      ((continuous_apply i).comp hS).mul ((continuous_apply j).comp hS)
    exact ((hg.comp continuous_fst).mul (hg.comp continuous_snd)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he (p : Ω × Ω) : Gaussian.overlap S p ^ 2 = ∑ i, ∑ j, h i j p := by
    rw [Gaussian.overlap,dotProduct,sq,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold h g
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sq]
  exact integral_prod_mul (g i j) (g i j)

variable (A : Frame I J)

def clear (v : Table I) := v - A.proj *ᵥ v

theorem clear_dot (x y : Table I) :
    clear A x ⬝ᵥ clear A y = x ⬝ᵥ y - A.proj *ᵥ x ⬝ᵥ A.proj *ᵥ y := by
  have hs : A.proj *ᵥ x ⬝ᵥ y = x ⬝ᵥ A.proj *ᵥ y := by
    rw [Gaussian.dot_pull A.proj x y,A.symmetric]
  unfold clear
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,A.dot_project,hs]
  ring

theorem clear_bound (x : Table I) :
    (∑ i, (clear A x i)^2) ≤ ∑ i, (x i)^2 := by
  have hn : 0 ≤ A.proj *ᵥ x ⬝ᵥ A.proj *ᵥ x := Finset.sum_nonneg fun _ _ =>
    mul_self_nonneg _
  have hh := (clear_dot A x x).trans_le (sub_le_self _ hn)
  simpa only [dotProduct,sq] using hh

omit [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω] [CompactSpace Ω] in
theorem clear_continuous (hS : Continuous S) : Continuous (fun ω => clear A (S ω)) :=
  hS.sub (A.continuous_project hS)

omit [SecondCountableTopology Ω] in
theorem row_clear_right (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hS : Continuous S) (hU : Continuous U) (i : I) :
    row μ S (fun ω => clear A (U ω)) i = clear A (row μ S U i) := by
  have hw (j k : I) (ω : Ω) : S ω i * (A.proj j k * U ω k) =
      A.proj j k * (S ω i * U ω k) := mul_left_comm _ _ _
  have hi (j k : I) :
      Integrable (fun ω => S ω i * (A.proj j k * U ω k)) μ := by
    simp only [hw]
    exact (row_integrable μ hS hU i k).const_mul _
  funext j
  change (∫ ω, S ω i * (U ω j - ∑ k, A.proj j k * U ω k) ∂μ) =
    row μ S U i j - ∑ k, A.proj j k * row μ S U i k
  simp only [mul_sub,Finset.mul_sum]
  rw [integral_sub (row_integrable μ hS hU i j)
    (integrable_finsetSum _ (fun k _ => hi j k)),integral_finsetSum _ (fun k _ => hi j k)]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by
    simp only [hw,integral_const_mul,row]

theorem residual_rows (μ : Measure Ω) [IsProbabilityMeasure μ] (hS : Continuous S) :
    Gaussian.residual μ S (A.project S) ≤
      ∑ i, ∑ j, row μ (fun ω => clear A (S ω)) S i j ^ 2 := by
  let R (ω : Ω) := clear A (S ω)
  have hR : Continuous R := clear_continuous A hS
  have he (p : Ω × Ω) : Gaussian.overlap S p - Gaussian.overlap (A.project S) p =
      Gaussian.overlap R p := (clear_dot A _ _).symm
  unfold Gaussian.residual
  simp_rw [he]
  rw [overlap_row μ hR]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [row_clear_right A μ hR hS i]
  exact clear_bound A _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Block
end
