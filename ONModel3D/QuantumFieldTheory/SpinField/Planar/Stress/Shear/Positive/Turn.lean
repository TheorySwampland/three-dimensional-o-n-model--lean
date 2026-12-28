module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Length

/-! The four rotations of the translating experiment cancel a scalar
response. This uses just the stream velocity in the first coordinate
plane. Its strain is trace free and has vanishing last diagonal entry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology RealInnerProductSpace

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space Good Word state vector pairing inner_vector)

variable {K : Kernel 2} {Δ B h : ℝ} {μ : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}


open Fixed.Construction.Response (velocity velocity_trace strain_diag)
open StressTensor.TwoPoint (transform_trace)

def turn : Fin 4 → Tensor :=
  ![1, !![0,-1,0; 1,0,0; 0,0,1], diagonal ![-1,-1,1], !![0,1,0; -1,0,0; 0,0,1]]

theorem turn_orthogonal (k : Fin 4) : (turn k).transpose * turn k = 1 := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [turn, Matrix.mul_apply, Fin.sum_univ_three, one_apply, diagonal_apply]

def rotate (k : Fin 4) (A : Tensor) : Tensor := turn k * A * (turn k).transpose

theorem rotate_trace (k : Fin 4) (A : Tensor) : (rotate k A).trace = A.trace :=
  transform_trace (turn_orthogonal k) A

theorem rotate_sum {A : Tensor} (hs : A.IsSymm) (ht : A.trace = 0) (hz : A 2 2 = 0) :
    (∑ k, rotate k A) = 0 := by
  rw [Matrix.trace_fin_three, hz, add_zero] at ht
  ext i j
  rw [Matrix.sum_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    norm_num [turn, rotate, Matrix.mul_apply, Fin.sum_univ_three, one_apply, diagonal_apply,
      hz, hs.apply 0 1, vecMul, dotProduct] <;> linarith

theorem rotate_strain (ψ : RealTest) (x : Point 2) :
    (∑ k, rotate k (strain (velocity ψ) x)) = 0 := by
  apply rotate_sum (strain_symm _ _) (velocity_trace ψ x)
  rw [strain_diag]
  simp [velocity]

variable {p q : Point 2}

theorem turn_injective (k : Fin 4) : Function.Injective (turn k).mulVec := by
  intro x y he
  apply_fun (turn k).transpose.mulVec at he
  rwa [mulVec_mulVec, mulVec_mulVec, turn_orthogonal, one_mulVec, one_mulVec] at he

theorem Proper.turns (hp : Proper p q) (k : Fin 4) :
    Proper ((turn k).mulVec p) ((turn k).mulVec q) := by
  have hi := turn_injective k
  exact ⟨fun e => hp.1 (hi (e.trans (mulVec_zero _).symm)),
    fun e => hp.2.1 (hi (e.trans (mulVec_zero _).symm)), hi.ne hp.2.2⟩

theorem half_turn (k : Fin 4) (p q : Point 2) :
    radius (half ((turn k).mulVec p) ((turn k).mulVec q)) = radius (half p q) := by
  rw [half, ← mulVec_sub, ← mulVec_smul, radius_mulVec (turn_orthogonal k)]
  rfl

/-- Each tested component is in the pointwise closure of bounded
magnetic readings. The witnessing vectors need not match between
polarizations or between radius scales. -/
def Prepared (K : Kernel 2) (Δ : ℝ) (P : PairResponse) : Prop :=
  ∀ A : Tensor, A.trace = 0 → Accessible K Δ (fun p q => P p q A)

variable {P : PairResponse}

theorem Prepared.cancel (hP : Prepared K Δ P)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 0))
    (hp : Proper p q) (ψ : RealTest) (x : Point 2) :
    (∑ k, P ((turn k).mulVec p) ((turn k).mulVec q) (rotate k (strain (velocity ψ) x))) = 0 := by
  have hl (k : Fin 4) : (rotate k (strain (velocity ψ) x)).trace = 0 := by
    rw [rotate_trace, velocity_trace]
  refine Eq.trans (Finset.sum_congr (g := fun k => P p q (rotate k (strain (velocity ψ) x)))
    rfl (fun k _ => (hP _ (hl k)).equal_length hν hS h hb (hp.turns k) hp
      (half_turn k p q))) ?_
  rw [← map_sum, rotate_strain, map_zero]

theorem inversion_turn (k : Fin 4) (x : Point 2) :
    inversion ((turn k).mulVec x) = (turn k).mulVec (inversion x) := by
  rw [inversion, inversion, radius_mulVec (turn_orthogonal k), mulVec_smul]

theorem turned_power (k : Fin 4) (x y : Point 2) :
    Inversion.power Δ ((turn k).mulVec x) ((turn k).mulVec y) = Inversion.power Δ x y := by
  rw [Inversion.power, ← mulVec_sub, radius_mulVec (turn_orthogonal k), Inversion.power]

theorem turned_physical (k : Fin 4) (Δ : ℝ) (P : PairResponse)
    (x y z : Point 2) (A : Tensor) :
    physical Δ P ((turn k).mulVec x) ((turn k).mulVec y) ((turn k).mulVec z) (rotate k A) =
      if x ≠ y ∧ x ≠ z ∧ y ≠ z then
        Inversion.power Δ y x * Inversion.power Δ z x / 2 *
          P ((turn k).mulVec (inversion (y - x))) ((turn k).mulVec (inversion (z - x)))
            (rotate k A)
      else 0 := by
  have hi := turn_injective k
  simp only [physical, ne_eq, hi.eq_iff, turned_power, ← mulVec_sub, inversion_turn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
