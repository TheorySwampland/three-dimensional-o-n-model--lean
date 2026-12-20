module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Identification
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Disc
public import Mathlib.Analysis.Convex.Hull
import ONModel3D.QuantumFieldTheory.SpinField.Critical.BulkPressure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Planar averages for the choice of direction in embedding/charge-axis.md,
lines 19–22. Apply the mean ergodic argument to the convex hull of
the translated planar coordinate, so every approximant also respects
all real-linear transformations of the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open MeasureTheory Filter
open scoped Topology
open QuantumFieldTheory.SpinField.Critical (integral_spin_component)
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord norm_coord_sq)

variable {N : ℕ+} {i j : Fin N} {μ : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

def sample (i j : Fin N) (σ : SpinConfiguration N) : ℂ := coord i j (σ 0)

def sampleAt (i j : Fin N) (x : Site) : C(SpinConfiguration N,ℂ) :=
  ⟨fun σ => coord i j (σ x),(continuous_coord i j).comp (continuous_apply x)⟩

theorem continuous_sample (i j : Fin N) : Continuous (sample i j) :=
  (sampleAt i j 0).continuous

def IsAverage (i j : Fin N) (A : C(SpinConfiguration N,ℂ)) : Prop :=
  A ∈ convexHull ℝ (Set.range (sampleAt i j))

variable {A : C(SpinConfiguration N,ℂ)}

theorem IsAverage.induction (hA : IsAverage i j A) {P : C(SpinConfiguration N,ℂ) → Prop}
    (hs : ∀ x, P (sampleAt i j x))
    (hc : ∀ F G : C(SpinConfiguration N,ℂ), P F → P G →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → P (a • F + b • G)) : P A := by
  refine mem_convexHull_iff.mp hA {G | P G} ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact hs x
  · intro F hF G hG a b ha hb hab
    exact hc F G hF hG a b ha hb hab

theorem IsAverage.norm_le (hij : i ≠ j) (hA : IsAverage i j A) (σ : SpinConfiguration N) :
    ‖A σ‖ ≤ 1 := by
  refine hA.induction (P := fun G => ‖G σ‖ ≤ 1) ?_ ?_
  · intro x
    change ‖coord i j (σ x)‖ ≤ 1
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,norm_coord_sq hij,one_pow]
    exact sub_le_self _ (sq_nonneg _)
  · intro F G hF hG a b ha hb hab
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    exact (add_le_add (mul_le_of_le_one_right ha hF) (mul_le_of_le_one_right hb hG)).trans_eq hab

theorem IsAverage.integral (hA : IsAverage i j A) (ht : IsTranslationInvariant μ) :
    (∫ σ, A σ ∂μ.toMeasure) = (magnetization μ i : ℂ) + Complex.I * (magnetization μ j : ℂ) := by
  refine hA.induction (P := fun G => (∫ σ, G σ ∂μ.toMeasure) =
    (magnetization μ i : ℂ) + Complex.I * (magnetization μ j : ℂ)) ?_ ?_
  · intro x
    have hc (k : Fin N) : Continuous (fun σ : SpinConfiguration N => ((σ x).val k : ℂ)) :=
      Complex.continuous_ofReal.comp ((EuclideanSpace.proj k).continuous.comp (continuous_spin N x))
    simp only [sampleAt,ContinuousMap.coe_mk,coord]
    rw [integral_add ((hc i).integrable_of_hasCompactSupport (.of_compactSpace _))
      (((hc j).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)),
      integral_const_mul,integral_complex_ofReal,integral_complex_ofReal,
      integral_spin_component ht,integral_spin_component ht]
  · intro F G hF hG a b _ _ hab
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply]
    rw [integral_add,integral_smul,integral_smul,hF,hG,← add_smul,hab,one_smul]
    · exact ((continuous_const_smul a).comp F.continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    · exact ((continuous_const_smul b).comp G.continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)

theorem IsAverage.equivariance (hA : IsAverage i j A) (L : ℂ →ₗ[ℝ] ℂ)
    {σ τ : SpinConfiguration N} (he : ∀ x, coord i j (τ x) = L (coord i j (σ x))) :
    A τ = L (A σ) := by
  refine hA.induction (P := fun G => G τ = L (G σ)) he ?_
  intro F G hF hG a b _ _ _
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,map_add,map_smul,hF,hG]

theorem IsAverage.shift (hA : IsAverage i j A) (a : Site) :
    IsAverage i j (A.comp ⟨_,continuous_shift a⟩) := by
  refine hA.induction (P := fun G => IsAverage i j (G.comp ⟨_,continuous_shift a⟩)) ?_ ?_
  · intro x
    exact subset_convexHull ℝ (Set.range (sampleAt i j)) ⟨a+x,rfl⟩
  · intro F G hF hG c d hc hd hcd
    exact convex_convexHull ℝ (Set.range (sampleAt i j)) hF hG hc hd hcd

theorem exists_average (hij : i ≠ j) (he : IsErgodicGibbsState β μ) :
    ∃ A : ℕ → C(SpinConfiguration N,ℂ), (∀ n, IsAverage i j (A n)) ∧
      ∀ᵐ σ ∂μ.toMeasure, Tendsto (fun n => A n σ) atTop
        (𝓝 ((magnetization μ i : ℂ) + Complex.I * (magnetization μ j : ℂ))) := by
  have hn : (convexHull ℝ (Set.range (sampleAt i j))).Nonempty :=
    ⟨_,subset_convexHull ℝ _ (Set.mem_range_self (0 : Site))⟩
  obtain ⟨g,A,hg,hA,hi,hl⟩ := exists_invariant_approximation he.2.1
    (convex_convexHull ℝ _) hn (fun a _ h => IsAverage.shift h a)
  have ha : ∀ n, IsAverage i j (A n) := hA
  obtain ⟨z,hz⟩ := invariant_ae_constant he hg hi
  have ht := tendsto_integral_of_dominated_convergence (μ := μ.toMeasure) (fun _ => 1)
    (fun n => (A n).continuous.aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (IsAverage.norm_le hij (ha n))) hl
  rw [integral_congr_ae (show g =ᵐ[μ.toMeasure] fun _ => z from hz),integral_const,
    probReal_univ,one_smul] at ht
  have hm := tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => ((ha n).integral he.2.1).symm))
  refine ⟨A,ha,?_⟩
  filter_upwards [hl,hz] with σ hσ hzσ
  rwa [hzσ,hm] at hσ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
end
