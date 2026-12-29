module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Rect.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Relabel

/-! The four triangular panels contract along their common diagonal legs.
The middle contraction of the longer panels satisfies Hilbert–Schmidt
Cauchy–Schwarz before the final trace-norm estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open Matrix
open scoped Kronecker

variable {A G T X : Type} [Fintype A] [Fintype G]

def split (J : Matrix X (A × A) ℝ) (J' : Matrix T (A × A × G) ℝ) :
    Matrix (X × X) (T × T) ℝ :=
  fun x t => ∑ a, ∑ b, ∑ c, ∑ d, ∑ g,
    J x.1 (a,b) * J x.2 (c,d) * J' t.1 (a,c,g) * J' t.2 (b,d,g)

private def middle (J' : Matrix T (A × A × G) ℝ) : Matrix ((A × A) × (A × A)) (T × T) ℝ :=
  fun z t => ∑ g, J' t.1 (z.1.1,z.2.1,g) * J' t.2 (z.1.2,z.2.2,g)

private theorem split_factor (J : Matrix X (A × A) ℝ) (J' : Matrix T (A × A × G) ℝ) :
    split J J' = (J ⊗ₖ J) * middle J' := by
  ext x t
  simp only [split,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,middle,Finset.mul_sum,mul_assoc]

private theorem trace_gram {K R : Type} [Fintype K] [Fintype R] (M : Matrix K R ℝ) :
    (M * Mᵀ).trace = ∑ i, ∑ j, (M i j)^2 := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,pow_two]

variable [Fintype T] [Fintype X]

private theorem middle_energy (J' : Matrix T (A × A × G) ℝ) :
    (middle J' * (middle J')ᵀ).trace ≤ (J' * J'ᵀ).trace^2 := by
  let energy (z : T × (A × A)) := ∑ g, (J' z.1 (z.2.1,z.2.2,g))^2
  have henergy : (∑ z, energy z) = (J' * J'ᵀ).trace := by
    simp only [energy,trace_gram,Fintype.sum_prod_type]
  let braid : (((A × A) × (A × A)) × (T × T)) ≃ (T × (A × A)) × (T × (A × A)) :=
    { toFun := fun z => ((z.2.1,(z.1.1.1,z.1.2.1)),(z.2.2,(z.1.1.2,z.1.2.2)))
      invFun := fun z => (((z.1.2.1,z.2.2.1),(z.1.2.2,z.2.2.2)),(z.1.1,z.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [trace_gram]
  calc
    _ ≤ ∑ z : (A × A) × (A × A), ∑ t : T × T,
        energy (t.1,(z.1.1,z.2.1)) * energy (t.2,(z.1.2,z.2.2)) :=
      Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ =>
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = (∑ z, energy z)^2 := by
      rw [← Fintype.sum_prod_type (fun z : ((A × A) × (A × A)) × (T × T) =>
        energy (z.2.1,(z.1.1.1,z.1.2.1)) * energy (z.2.2,(z.1.1.2,z.1.2.2))),
        pow_two,Finset.sum_mul]
      simp only [Finset.mul_sum]
      exact (braid.sum_comp (fun z => energy z.1 * energy z.2)).trans (Fintype.sum_prod_type _)
    _ = _ := by rw [henergy]

private theorem pair_relabel {K L R L' R' : Type} [Fintype K] [Fintype L] [Fintype R]
    [Fintype L'] [Fintype R'] [DecidableEq L'] [DecidableEq R']
    (P : Matrix K L ℝ) (Q : Matrix K R ℝ) (l : L' ≃ L) (r : R' ≃ R) :
    Balance.Joint.mass ((Pᵀ*Q).submatrix l r) ≤
      Real.sqrt ((P*Pᵀ).trace) * Real.sqrt ((Q*Qᵀ).trace) := by
  have h := Balance.Joint.mass_pair (P.submatrix (Equiv.refl K) l) (Q.submatrix (Equiv.refl K) r)
  rw [Joint.trace_cross_relabel (Equiv.refl K) l,Joint.trace_cross_relabel (Equiv.refl K) r] at h
  simpa only [transpose_submatrix,submatrix_mul_equiv] using h

private theorem factor_bounds (J : Matrix X (A × A) ℝ) (J' : Matrix T (A × A × G) ℝ) :
    Real.sqrt (((J ⊗ₖ J)ᵀ * (J ⊗ₖ J)).trace) = (J*Jᵀ).trace ∧
      Real.sqrt ((middle J' * (middle J')ᵀ).trace) ≤ (J'*J'ᵀ).trace := by
  have hn (M : Matrix X (A × A) ℝ) : 0 ≤ (M*Mᵀ).trace := by
    rw [trace_gram]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hn' : 0 ≤ (J'*J'ᵀ).trace := by
    rw [trace_gram]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  constructor
  · rw [trace_mul_comm,← kroneckerMap_transpose,← mul_kronecker_mul,trace_kronecker,← pow_two,
      Real.sqrt_sq (hn J)]
  · exact (Real.sqrt_le_sqrt (middle_energy J')).trans_eq (Real.sqrt_sq hn')

variable {X' T' : Type} [Fintype X'] [Fintype T'] [DecidableEq X'] [DecidableEq T']

theorem mass_split_relabel (J : Matrix X (A × A) ℝ) (J' : Matrix T (A × A × G) ℝ)
    (l : X' ≃ X × X) (r : T' ≃ T × T) :
    Balance.Joint.mass ((split J J').submatrix l r) ≤ (J*Jᵀ).trace * (J'*J'ᵀ).trace := by
  obtain ⟨hL,hR⟩ := factor_bounds J J'
  have h := pair_relabel (J ⊗ₖ J)ᵀ (middle J') l r
  rw [transpose_transpose,← split_factor,hL] at h
  have hn : 0 ≤ (J*Jᵀ).trace := hL ▸ Real.sqrt_nonneg (((J ⊗ₖ J)ᵀ * (J ⊗ₖ J)).trace)
  exact h.trans (mul_le_mul_of_nonneg_left hR hn)

theorem mass_split_transpose_relabel (J : Matrix X (A × A) ℝ) (J' : Matrix T (A × A × G) ℝ)
    (l : T' ≃ T × T) (r : X' ≃ X × X) :
    Balance.Joint.mass ((split J J')ᵀ.submatrix l r) ≤ (J*Jᵀ).trace * (J'*J'ᵀ).trace := by
  obtain ⟨hL,hR⟩ := factor_bounds J J'
  have h := pair_relabel (middle J') (J ⊗ₖ J)ᵀ l r
  rw [transpose_transpose,← transpose_mul,← split_factor,hL,mul_comm] at h
  have hn : 0 ≤ (J*Jᵀ).trace := hL ▸ Real.sqrt_nonneg (((J ⊗ₖ J)ᵀ * (J ⊗ₖ J)).trace)
  exact h.trans (mul_le_mul_of_nonneg_left hR hn)

theorem mass_split [DecidableEq X] [DecidableEq T]
    (J : Matrix X (A × A) ℝ) (J' : Matrix T (A × A × G) ℝ) :
    Balance.Joint.mass (split J J') ≤ (J*Jᵀ).trace * (J'*J'ᵀ).trace :=
  mass_split_relabel J J' (Equiv.refl _) (Equiv.refl _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
