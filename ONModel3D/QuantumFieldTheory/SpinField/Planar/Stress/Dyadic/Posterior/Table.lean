module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Definition

/-! Affine chains are averages of mixed derivatives of one finite
Gaussian marginal. Only tuples of distinct positions are retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Critical Mesh.Grid

variable {I : Type} [Fintype I] {T : Table I}
    {P : Motion I (SpinConfiguration 2)} {ν : Law}

open scoped Classical in
/-- The coefficient and the location cutoff are the same for the
posterior and the derivative representation. -/
def derivativeChain (ν : Law) (M : ℝ) (c : Part) (T : Table I)
    (P : Motion I (SpinConfiguration 2)) (y : I × Fin 2 → ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ)⁻¹ * ∑ i : Fin n → I,
    if Included T M n i then
      ∑ b : Fin n → Axis, Mesh.Chain.weight n (polarization c) (T.pos ∘ i) b *
        P.reading ν y n i b T.signal
    else 0

theorem chain_eq_derivative (hS : ∀ u, Continuous (T.signal u))
    (hV : P.velocity = T.velocity) (ν : Law) (M : ℝ) (c : Part)
    (y : I × Fin 2 → ℝ) (n : ℕ) :
    chain ν M c T y n = derivativeChain ν M c T P y n := by
  unfold chain derivativeChain
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rename_i hi
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [P.reading_eq_mixed ν hS y n i b hi.2.1, hV]
  · rfl

theorem root_eq_derivative (hS : ∀ u, Continuous (T.signal u))
    (hV : P.velocity = T.velocity) (ν : Law) (M : ℝ) (c : Part) (σ : SpinConfiguration 2) :
    root ν M c T σ = ∫ ξ, (derivativeChain ν M c T P (Mesh.Grid.report T σ ξ) 2 +
      derivativeChain ν M c T P (Mesh.Grid.report T σ ξ) 3) ∂noise I := by
  unfold root Mesh.Grid.strain
  simp only [chain_eq_derivative hS hV]

theorem root_eq_affine (hS : ∀ u, Continuous (T.signal u))
    (hV : ∀ i b j, Continuous (T.velocity i b j))
    (ν : Law) (M : ℝ) (c : Part) (σ : SpinConfiguration 2) :
    let P := Motion.affine T.velocity hV
    root ν M c T σ = ∫ ξ, (derivativeChain ν M c T P (Mesh.Grid.report T σ ξ) 2 +
      derivativeChain ν M c T P (Mesh.Grid.report T σ ξ) 3) ∂noise I :=
  root_eq_derivative hS (Motion.velocity_affine T.velocity hV) ν M c σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
