module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Word

/-! Pair transfer matrices while summing their common labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint

open Matrix
open scoped Kronecker
open Balance.Heat.Board

variable {W J J' : Type} [Fintype W]

def mix (A : W → Matrix J J ℝ) (B : W → Matrix J' J' ℝ) :
    Matrix (J × J') (J × J') ℝ :=
  ∑ w, A w ⊗ₖ B w

theorem mix_self (A : W → Matrix J J ℝ) : mix A A = Balance.reflected A := rfl

theorem mix_isHermitian {A : W → Matrix J J ℝ} {B : W → Matrix J' J' ℝ}
    (hA : ∀ w, (A w).IsHermitian) (hB : ∀ w, (B w).IsHermitian) :
    (mix A B).IsHermitian := by
  change (mix A B)ᴴ = mix A B
  rw [conjTranspose_eq_transpose_of_trivial]
  simp only [mix,transpose_sum,← kroneckerMap_transpose]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← conjTranspose_eq_transpose_of_trivial (A w), (hA w).eq,
    ← conjTranspose_eq_transpose_of_trivial (B w), (hB w).eq]

variable [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']

theorem mix_interval (A : W → Matrix J J ℝ) (B : W → Matrix J' J' ℝ) (L : ℕ) :
    mix (Time.interval A L) (Time.interval B L) = (mix A B)^L := by
  induction L with
  | zero =>
    simp only [mix,Time.interval,Fintype.sum_unique,List.ofFn_zero,List.prod_nil,
      one_kronecker_one,pow_zero]
  | succ L ih =>
    unfold mix at ih ⊢
    rw [← (Fin.consEquiv (fun _ : Fin (L+1) => W)).sum_comp,Fintype.sum_prod_type,
      pow_succ',← ih,Matrix.sum_mul]
    simp only [Time.interval,Fin.consEquiv_apply,List.ofFn_succ,List.prod_cons,
      Fin.cons_zero,Fin.cons_succ,mul_kronecker_mul,Matrix.mul_sum]

theorem mix_slab {I K : Type} [Fintype I] [Fintype K]
    (A : I × K → Matrix J J ℝ) (B : I × K → Matrix J' J' ℝ) (L : ℕ) :
    mix (fun y => Matrix.of fun a b => Time.slab A L y (a,b))
      (fun y => Matrix.of fun a b => Time.slab B L y (a,b)) = (mix A B)^L := by
  rw [← mix_interval A B]
  let e := Equiv.arrowProdEquivProdArrow (Fin L) (fun _ => I) (fun _ => K)
  exact e.symm.sum_comp fun w => Time.interval A L w ⊗ₖ Time.interval B L w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint
end
