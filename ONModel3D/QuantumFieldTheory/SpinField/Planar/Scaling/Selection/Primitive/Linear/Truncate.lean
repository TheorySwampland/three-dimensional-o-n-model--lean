module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Valuation.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Terminal.Diagonal
public import UniqueCFT.Analysis.Rigidity.Approx.Product
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring

/-! Replace a formal matrix by a convergent matrix with the same
finite jet. Its adjugate provides polynomial perturbation columns and
an exact parametrization of every sufficiently high-order tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Linear

open PowerSeries Selection.Terminal Selection.Valuation Matrix
open UniqueCFT.Rigidity.Approx (Conv convergent)

def part (n : ℕ) (x : Series) : Series :=
  ∑ j ∈ Finset.range n, C (coeff j x) * X^j

theorem coeff_part (n : ℕ) (x : Series) (l : ℕ) :
    coeff l (part n x) = if l < n then coeff l x else 0 := by
  rw [part,map_sum]
  by_cases hl : l < n
  · rw [Finset.sum_eq_single_of_mem l (Finset.mem_range.mpr hl),
      coeff_C_mul_X_pow,ite_eq_left rfl,ite_eq_left hl]
    exact fun j _ hj => by rw [coeff_C_mul_X_pow,ite_eq_right hj.symm]
  rw [ite_eq_right hl]
  exact Finset.sum_eq_zero fun j hj => by
    rw [coeff_C_mul_X_pow,ite_eq_right (show l ≠ j by rintro rfl; exact hl (Finset.mem_range.mp hj))]

theorem part_conv (n : ℕ) (x : Series) : Conv (part n x) :=
  Conv.sum _ fun _ _ => (Conv.C _).mul ((Conv.X ()).pow _)

theorem tail (n : ℕ) (x : Series) : X^n ∣ x - part n x := by
  rw [X_pow_dvd_iff]
  exact fun j hj => by rw [map_sub,coeff_part,ite_eq_left hj,sub_self]

theorem same_coeff {k : ℕ} {x y : Series} (h : reduction k x = reduction k y)
    {l : ℕ} (hl : l ≤ k) : coeff l x = coeff l y := by
  rw [← sub_eq_zero,← map_sub,reduction_zero] at h
  exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans (h l hl))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem approximate_matrix (k : ℕ) (M : Matrix ι ι Series) :
    ∃ Q : Matrix ι ι Series, (∀ i j, Conv (Q.adjugate i j)) ∧
      reduction k Q.det = reduction k M.det ∧
      ∀ i j, reduction k (Q.adjugate i j) = reduction k (M.adjugate i j) := by
  let N : Matrix ι ι (convergent Unit) :=
    Matrix.of fun i j => ⟨part (k+1) (M i j),part_conv _ _⟩
  let f := (convergent Unit).val.toRingHom
  let Q := f.mapMatrix N
  have he : (reduction k).mapMatrix Q = (reduction k).mapMatrix M := by
    ext i j
    change reduction k (part (k+1) (M i j)) = reduction k (M i j)
    rw [← sub_eq_zero,← map_sub,reduction_zero]
    exact fun l hl => by rw [map_sub,coeff_part,ite_eq_left (Nat.lt_succ_of_le hl),sub_self]
  refine ⟨Q,fun i j => ?_,?_,fun i j => ?_⟩
  · unfold Q
    rw [← RingHom.map_adjugate]
    exact (N.adjugate i j).property
  · rw [RingHom.map_det,RingHom.map_det,he]
  have hh : (reduction k).mapMatrix Q.adjugate = (reduction k).mapMatrix M.adjugate := by
    rw [RingHom.map_adjugate,RingHom.map_adjugate,he]
  exact congrArg (fun A => A i j) hh

theorem factor_tail (Q : Matrix ι ι Series) {k : ℕ} {d : Seriesˣ}
    (hQ : Q.det = (X : Series)^k * (d : Series)) (r : ℕ) (x : ι → Series) :
    ∃ v : ι → Series, (∀ j, constantCoeff (v j) = 0) ∧
      ∀ i, x i = part (r+k+1) (x i) + X^r * ∑ j, Q.adjugate i j * v j := by
  choose w hw using fun i => tail (r+k+1) (x i)
  let v := (X * (↑d⁻¹ : Series)) • (Q *ᵥ w)
  refine ⟨v,fun j => ?_,fun i => ?_⟩
  · change constantCoeff (X * (↑d⁻¹ : Series) * (Q *ᵥ w) j) = 0
    rw [map_mul,map_mul,constantCoeff_X,zero_mul,zero_mul]
  change x i = _ + X^r * (Q.adjugate *ᵥ v) i
  unfold v
  rw [mulVec_smul,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,
    Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hQ,← sub_eq_iff_eq_add']
  rw [hw]
  calc
    _ = X^(r+k+1) * w i * ((↑d⁻¹ : Series) * (d:Series)) := by rw [d.inv_mul,mul_one]
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Linear
end
