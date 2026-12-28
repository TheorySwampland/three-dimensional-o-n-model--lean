module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble.Square

/-! A finite signed magnetic polynomial with an arbitrary coefficient
on each ordered tuple, allowing repeated sites. Its square is the
Gram form of the original spin moments, including all diagonals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local

open Critical NonGaussian MeasureTheory Stress.Fixed
open Selection.Observation.Estimate (weight mass_bound summable_term)
open Selection.Observation.Lattice (term)

variable {n : ℕ} (D : Finset Site) (l : Fin n → Fin 2) (b : (Fin n → Site) → ℝ)

def polynomial : Observable := fun σ =>
  ∑ z : Fin n → ↥D, b (tupleEmbedding n D z) *
    ∏ i, (σ (tupleEmbedding n D z i)).val (l i)

theorem polynomial_continuous : Continuous (polynomial D l b) :=
  continuous_finsetSum _ fun z _ =>
    continuous_const.mul (continuous_spinProduct (N := 2) l (tupleEmbedding n D z))

def doubled : ((Fin n → ↥D) × (Fin n → ↥D)) ↪ (Fin (n + n) → Site) where
  toFun z := Fin.append (tupleEmbedding n D z.1) (tupleEmbedding n D z.2)
  inj' := by
    intro x y h
    refine Prod.ext ((tupleEmbedding n D).injective (funext fun i => ?_))
      ((tupleEmbedding n D).injective (funext fun i => ?_))
    · simpa only [Fin.append_left] using congrFun h (Fin.castAdd n i)
    · simpa only [Fin.append_right] using congrFun h (Fin.natAdd n i)

theorem gram (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    (∫ σ, polynomial D l b σ ^ 2 ∂ν.toMeasure) =
      ∑ z : (Fin n → ↥D) × (Fin n → ↥D),
        b (tupleEmbedding n D z.1) * b (tupleEmbedding n D z.2) *
          spinMoment ν (Fin.append l l) (doubled D z) := by
  let K (z : (Fin n → ↥D) × (Fin n → ↥D)) :=
    b (tupleEmbedding n D z.1) * b (tupleEmbedding n D z.2)
  let G (z : (Fin n → ↥D) × (Fin n → ↥D)) (σ : SpinConfiguration 2) :=
    ∏ i, (σ (doubled D z i)).val (Fin.append l l i)
  have hi (z) : Integrable (fun σ => K z * G z σ) ν.toMeasure :=
    ((continuous_spinProduct (N := 2) (Fin.append l l) (doubled D z)).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _
  have he (σ : SpinConfiguration 2) : polynomial D l b σ ^ 2 = ∑ z, K z * G z σ := by
    rw [polynomial, sq, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [G, K]
    rw [Fin.prod_univ_add (a := n) (b := n)]
    simp only [doubled, Function.Embedding.coeFn_mk, Fin.append_left, Fin.append_right]
    rw [mul_mul_mul_comm]
    refine congrArg (_ * ·) (congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
      (Finset.prod_congr rfl fun i _ => ?_))
    · exact congrArg (fun j => (σ (tupleEmbedding n D x i)).val j) (Fin.append_left l l i).symm
    · exact congrArg (fun j => (σ (tupleEmbedding n D y i)).val j) (Fin.append_right l l i).symm
  simp_rw [he]
  rw [integral_finsetSum _ (fun z _ => hi z)]
  simp only [integral_const_mul, G, K, spinMoment]

theorem polynomial_sub (c : (Fin n → Site) → ℝ) :
    polynomial D l (b - c) = polynomial D l b - polynomial D l c := by
  funext σ
  simp only [polynomial, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem polynomial_zero : polynomial D l 0 = 0 := by
  funext σ
  simp [polynomial]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local
end
