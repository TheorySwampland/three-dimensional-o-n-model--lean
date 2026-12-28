module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Smoothing.Contraction

/-! A uniform bound for the integral of the strain over lattice centers,
followed by summation of the magnetic approximation error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Smoothing

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open ContactGrid QFTInfra.CFT
open Critical.Interaction hiding radius
open NonGaussian


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {b : Spacing} {f g : RealTest}

variable {A : Point 2 → Tensor} {Q : SpinConfiguration 2 → Tensor}
    {F G : Observable} {B : ℝ}

def mass (A : Point 2 → Tensor) (b : Spacing) : ℝ :=
  ∑' x : Site, b.val ^ 3 * size (A (position b x))

theorem bounded_mass (hA : IsWindow A) : ∃ C : ℝ, 0 < C ∧ ∀ n, mass A (mesh n) ≤ C := by
  let f : Config 2 1 → ℝ := fun y => size (A (y 0))
  have hf : Continuous f := continuous_finsetSum _ (fun i _ => continuous_finsetSum _
    fun j _ => ((hA.continuous_entry i j).comp (continuous_apply 0)).abs)
  have hc : HasCompactSupport f := by
    have hK := isCompact_pi_infinite (s := fun _ : Fin 1 => tsupport A) (fun _ => hA.1)
    refine hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hK.isClosed)
    intro y hy i
    fin_cases i
    apply subset_tsupport
    intro hz
    apply hy
    change A (y 0) = 0 at hz
    simp only [f, hz, size_zero]
  obtain ⟨C, hC⟩ := (tendsto_sample mesh_vanishing hf hc).bddAbove_range
  refine ⟨|C| + 1, by positivity, fun n => ?_⟩
  have he := hC (Set.mem_range_self n)
  rw [← (Equiv.funUnique (Fin 1) Site).symm.tsum_eq] at he
  exact (he.trans (le_abs_self _)).trans (le_add_of_nonneg_right zero_le_one)

/-- Unprojected lattice response for an arbitrary magnetic factor. -/
def evaluate (ν : ProbabilityMeasure (SpinConfiguration 2)) (Q : SpinConfiguration 2 → Tensor)
    (A : Point 2 → Tensor) (b : Spacing) (F : Observable) : ℝ :=
  ∑' x : Site, b.val ^ 3 * ∫ σ, contraction (A (position b x))
    (Q (QFTInfra.Lattice.MaximalCorrelation.translate x σ)) * F σ ∂ν.toMeasure

theorem evaluate_error (hν : IsFreeBoundaryState betaChi ν) (hQ : OriginBound ν Q B)
    (hA : IsWindow A) (b : Spacing) (hF : Continuous F) (hG : Continuous G) :
    |evaluate ν Q A b F - evaluate ν Q A b G| ≤
      mass A b * (B * Real.sqrt (∫ σ, (F σ - G σ) ^ 2 ∂ν.toMeasure)) := by
  classical
  let s := (finite_position_support b hA.1).toFinset
  have hz (x : Site) (hx : x ∉ s) : A (position b x) = 0 :=
    by_contra (fun hu => hx ((finite_position_support b hA.1).mem_toFinset.mpr hu))
  rw [evaluate, evaluate, mass, tsum_eq_sum (s := s), tsum_eq_sum (s := s),
    tsum_eq_sum (s := s)]
  · rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_pos (pow_pos b.property _), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((hQ.shift hν x).error hF hG (A (position b x))) (pow_nonneg b.property.le _)
  all_goals
    intro x hx
    simp [hz x hx, size_zero, contraction]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Smoothing
end
