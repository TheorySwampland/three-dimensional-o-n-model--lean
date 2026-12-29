module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Modes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Price a spatial reflection using the shorter unweighted
partition and four copies of a flat trace. A product density is
the one-dimensional transfer case. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space

open Matrix Real
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {P Q : Matrix (I × I) (I × I) ℝ} {S : Matrix J J ℝ} {ρ z y F C r s ε : ℝ}

theorem product_modes (hP : 0 ≤ P) (ht : P.trace = z) (hz : 0 < z)
    (he : ∃ X : Matrix I I ℝ, P = X ⊗ₖ X) (hc : 0 ≤ C*r) (hs : 0 < s) (hu : 0 ≤ ε*r) :
    Heat.Modes (z⁻¹ • P) C r s ε := by
  obtain ⟨X,hX⟩ := he
  let A : Unit → Matrix I I ℝ := fun _ => X
  let T := (1 : Matrix Unit Unit ℝ)
  have hk : ∀ m : ℕ, Board.sew A (T^m) = P := by
    intro m
    simp only [A,T,one_pow,Board.sew,Fintype.sum_unique,one_apply_eq,one_smul,hX]
  rw [← hk (2*0+0)]
  refine modes A (T := T) (ρ := 1) (m := 0) PosSemidef.one zero_lt_one
    (by simp [T]) hz 0 0 (by rw [hk]; exact hP) hs (by simp) ?_ ?_
  · rw [hk,ht,one_pow,one_div,inv_mul_cancel₀ hz.ne']
    exact one_le_pow₀ (Real.one_le_exp_iff.mpr hc)
  · simpa [T,Matrix.trace] using Real.one_le_exp_iff.mpr hu

private theorem cost {v : ℕ} (hρ : 0 < ρ) (hz : 0 < z) (hy : 0 < y)
    (h : log y + 4*(v:ℝ)*log ρ - log z ≤ 2*(C*r)) :
    (ρ^4)^v/z*y ≤ exp (C*r)^2 := by
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) hy.ne',
    log_div (by positivity) hz.ne',log_pow,log_pow,log_pow,log_exp]
  norm_num only [Nat.cast_ofNat]
  linarith only [h]

private theorem moment {m : ℕ} (hρ : 0 < ρ) (hF : 0 < F)
    (h : log F - (m:ℝ)*log ρ ≤ ε*r/4) :
    F^4/(ρ^4)^m ≤ exp (ε*r) := by
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_div (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_exp]
  norm_num only [Nat.cast_ofNat]
  linarith only [h]

theorem log_modes (A : J → Matrix I I ℝ) {m q u v : ℕ}
    (hp : S.PosSemidef) (hn : ‖S‖ ≤ ρ^4) (ht : (S^m).trace = F^4)
    (hρ : 0 < ρ) (hF : 0 < F) (hz : 0 < z) (hy : 0 < y)
    (hu : u = 4*q) (hv : v = 2*q) (hs : 0 < s) (hm : (m:ℝ) ≤ v*s)
    (hP : P = Board.sew A (S^u)) (hQ : Q = Board.sew A (S^v))
    (hq : 0 ≤ Q) (hY : Q.trace = y)
    (hc : log y + 4*(v:ℝ)*log ρ - log z ≤ 2*(C*r))
    (he : log F - m*log ρ ≤ ε*r/4) :
    Heat.Modes (z⁻¹ • P) C r s ε := by
  subst u v
  rw [hP,show 4*q = 2*q+2*q by omega]
  refine modes A hp (pow_pos hρ 4) hn hz q (2*q) (by rw [← hQ]; exact hq) hs hm ?_ ?_
  · rw [← hQ,hY]
    exact cost hρ hz hy hc
  · rw [ht]
    exact moment hρ hF he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space
