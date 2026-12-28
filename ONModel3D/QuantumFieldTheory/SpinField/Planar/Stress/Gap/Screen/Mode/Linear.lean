module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Mode.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Matching

/-! # Subtraction and rescaling of bounded magnetic tables -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Mode

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open Insertion.Radial
open scoped Topology InnerProductSpace Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ A C ε δ ρ t : ℝ}
    {F G : Point 2 → Point 2} {φ ψ : Point 2 → ℝ}
    {n : ℕ → ℕ} {m k r d : ℕ}

variable {D : ℝ} {P Q : Poly r}

def difference (P Q : Poly r) : Poly r :=
  ⟨P.size + Q.size, Fin.append P.coeff (-Q.coeff), Fin.append P.term Q.term⟩

theorem eval_difference (P Q : Poly r) : (difference P Q).eval = P.eval - Q.eval := by
  funext σ
  change (∑ i : Fin (P.size + Q.size), Fin.append P.coeff (-Q.coeff) i *
    (Fin.append P.term Q.term i).eval σ) = _
  rw [Fin.sum_univ_add]
  simp only [Poly.eval, Fin.append_left, Fin.append_right,
    Pi.neg_apply, Pi.sub_apply, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem table_difference (P Q : Poly r) :
    table K Δ F φ z δ (difference P Q) =
      table K Δ F φ z δ P - table K Δ F φ z δ Q := by
  change (∑ i : Fin (P.size + Q.size), Fin.append P.coeff (-Q.coeff) i •
    row K Δ F φ z δ (Fin.append P.term Q.term i)) = _
  rw [Fin.sum_univ_add]
  simp only [table, Fin.append_left, Fin.append_right,
    Pi.neg_apply,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem bound_difference (hu : 0 ≤ Report.unit ν r)
    (hp : P.Bound ν d C) (hq : Q.Bound ν m D) :
    (difference P Q).Bound ν (d+m) (max C D) := by
  refine ⟨Nat.add_le_add hp.size hq.size, ?_, ?_⟩
  · intro i
    change |Fin.append P.coeff (-Q.coeff) i| ≤ _
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact (hp.coeff i).trans (le_max_left ..)
    | right i =>
      rw [Fin.append_right, Pi.neg_apply, abs_neg]
      exact (hq.coeff i).trans (le_max_right ..)
  · intro i
    change (Fin.append P.term Q.term i).Bound ν (d+m) (max C D)
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      refine ⟨(hp.term i).degree.trans (Nat.le_add_right _ _), fun j x => ?_⟩
      exact ((hp.term i).weight j x).trans (div_le_div_of_nonneg_right (le_max_left ..) hu)
    | right i =>
      rw [Fin.append_right]
      refine ⟨(hq.term i).degree.trans (Nat.le_add_left _ _), fun j x => ?_⟩
      exact ((hq.term i).weight j x).trans (div_le_div_of_nonneg_right (le_max_right ..) hu)

theorem odd_difference (hp : P.OddBoth) (hq : Q.OddBoth) :
    (difference P Q).OddBoth := by
  intro i
  change Fin.append P.coeff (-Q.coeff) i ≠ 0 → (Fin.append P.term Q.term i).OddBoth
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Fin.append_left]
    exact hp i
  | right i =>
    rw [Fin.append_right, Fin.append_right, Pi.neg_apply, neg_ne_zero]
    exact hq i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Mode
end
