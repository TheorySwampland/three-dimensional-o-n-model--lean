module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Thread.Definition
import Mathlib.Tactic.Ring

/-! Regroup the four paired boundary factors into independent weights for each sheet. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Thread

open Matrix
open scoped Kronecker

variable {P J : Type*} [Fintype P] [Fintype J]

private abbrev Index (P : Type*) := (P × P) × (P × P)

private def coefficient (w : Matrix P P ℝ) (z : Index P) : ℝ :=
  (w ⊗ₖ w) z.1 z.2

omit [Fintype J] in
private theorem sum_flat (w : Matrix P P ℝ) (A : Index P → Matrix J J ℂ) :
    sum w A = ∑ z : Index P, (coefficient w z : ℂ) • A z := by
  rw [Fintype.sum_prod_type]
  rfl

omit [Fintype J] in
private theorem map_weighted (w : Matrix P P ℝ) (A : Index P → Matrix J J ℂ) :
    (∑ z : Index P, (coefficient w z : ℂ) • A z).map (starRingEnd ℂ) =
      ∑ z : Index P, (coefficient w z : ℂ) • (A z).map (starRingEnd ℂ) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
    Complex.conj_ofReal]

private theorem trace_sums {S : Type*} [Fintype S] (A B C D : S → Matrix J J ℂ) :
    ((∑ a, A a) * (∑ b, B b) * (∑ c, C c) * (∑ d, D d)).trace =
      ∑ a, ∑ b, ∑ c, ∑ d, (A a * B b * C c * D d).trace := by
  simp only [mul_assoc, ← Matrix.trace_sum, ← Matrix.mul_sum, ← Matrix.sum_mul]

private theorem sum_four {S R : Type*} [Fintype S] [AddCommMonoid R] (f : Four S → R) :
    (∑ z, f z) = ∑ a, ∑ b, ∑ c, ∑ d, f ((a,b),(c,d)) := by
  simp only [Fintype.sum_prod_type]

private def weave : Four (P × P) × Four (P × P) ≃ Four (Index P) :=
  let a := Equiv.prodProdProdComm P P P P
  let b := (Equiv.prodProdProdComm (P × P) (P × P) (P × P) (P × P)).trans (a.prodCongr a)
  (Equiv.prodProdProdComm (Index P) (Index P) (Index P) (Index P)).trans (b.prodCongr b)

omit [Fintype P] in
private theorem weave_apply (x y : Four (P × P)) :
    weave (x,y) = ((cell x.1.1 y.1.1,cell x.1.2 y.1.2),
      (cell x.2.1 y.2.1,cell x.2.2 y.2.2)) := rfl

theorem expand (w : Matrix P P ℝ) (A B C D : (P × P) × (P × P) → Matrix J J ℂ) :
    (sum w A * (sum w B)ᵀ * (sum w C).map (starRingEnd ℂ) * (sum w D)ᴴ).trace =
      ∑ x : Four (P × P), ∑ y : Four (P × P), ((price w x * price w y : ℝ) : ℂ) *
        (A (cell x.1.1 y.1.1) * (B (cell x.1.2 y.1.2))ᵀ *
          (C (cell x.2.1 y.2.1)).map (starRingEnd ℂ) * (D (cell x.2.2 y.2.2))ᴴ).trace := by
  let f (z : Four (Index P)) :=
    ((coefficient w z.1.1 * coefficient w z.1.2 * coefficient w z.2.1 * coefficient w z.2.2 : ℝ) : ℂ) *
      (A z.1.1 * (B z.1.2)ᵀ * (C z.2.1).map (starRingEnd ℂ) * (D z.2.2)ᴴ).trace
  calc
    _ = ∑ z : Four (Index P), f z := by
      simp only [sum_flat, Matrix.transpose_sum, Matrix.conjTranspose_sum, map_weighted]
      rw [trace_sums, sum_four f]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      simp only [f, Matrix.transpose_smul, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
        smul_eq_mul, Complex.ofReal_mul]
      ring
    _ = ∑ z : Four (P × P) × Four (P × P), f (weave z) := (Equiv.sum_comp weave f).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [f, weave_apply, coefficient, cell, Matrix.kronecker_apply, price, Complex.ofReal_mul]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Thread
end
