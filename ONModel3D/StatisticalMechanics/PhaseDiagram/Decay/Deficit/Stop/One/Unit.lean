module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Start
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Noise
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Cost
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Tensor

/-! A scalar reading as a rectangular table with one column. The fourth Schatten norm here
is exactly the square norm of the vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

variable {Y Z V Ω : Type} [Fintype Y] [MeasurableSpace Ω] {μ : Measure Ω}
  {K k : ℕ} {T : Walk μ K} {S : Low.Stop T} {ξ : Record K}

def vector (x : Y → ℝ) : Matrix Y Unit ℝ := .of fun i _ => x i

theorem unit_sq (M : Matrix Y Unit ℝ) : norm 4 M ^ 2 = ∑ y, M y () ^ 2 := by
  rw [norm_four_sq,Low.norm_two_unit,Matrix.mul_apply]
  simp only [transpose_apply,← sq]
  exact abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)

theorem unit_one : norm 4 (1 : Matrix Unit Unit ℝ) = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _ _) zero_le_one).mp ?_
  rw [unit_sq]
  simp

theorem norm_vector (x : EuclideanSpace ℝ Y) :
    norm 4 (vector x) = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _ _) (norm_nonneg _)).mp ?_
  rw [unit_sq,EuclideanSpace.norm_sq_eq]
  simp only [vector,of_apply,Real.norm_eq_abs,sq_abs]

theorem vector_form (x z : Y → ℝ) :
    z ⬝ᵥ (vector x * (vector x)ᵀ) *ᵥ z = (z ⬝ᵥ x)^2 := by
  rw [show vector x * (vector x)ᵀ = (vector x)ᵀᵀ * (vector x)ᵀ by rw [transpose_transpose],
    dot_transpose_mul]
  simp only [dotProduct,Fintype.sum_unique,mulVec,transpose_apply,vector,of_apply]
  simp [mul_comm,sq]

/-- Conditional Cauchy in matrix form, tested in an arbitrary direction. -/
theorem Column.outer (B : Column S V) (w : Y → ℝ) (a : Y → Entry V) (hk : k ≤ S.time ξ) :
    let M := vector fun y => w y * T.single B.Q B.F k ξ (a y)
    Below (M * Mᵀ) (groupMatrix w a (T.pairTable B.Q k ξ)) := by
  intro M
  have h₁ := groupMatrix_pos w a (T.kernel_pair B.hQ k ξ)
  have h₂ : (M * Mᵀ).PosSemidef := by
    simpa only [transpose_transpose] using posSemidef_transpose_mul Mᵀ
  refine (below_iff h₂.isHermitian h₁.isHermitian).mpr fun z => ?_
  rw [vector_form]
  exact (T.single_form w a B.hQ B.hF k ξ z).trans
    (mul_le_of_le_one_left ((posSemidef_iff.mp h₁).2 z)
      (Slice.mean_sq_one B.hF B.bounded (S.mass_ne hk)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
