module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The pressure contributions of the four running columns and the
two gaps add to the full volume term. The lower bound on the partition
function absorbs this common pressure term. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

private theorem scalar_account {d a Y t L g R p K M ε Z P Q : ℝ}
    (ht : t = 2*L+2*g) (hZ : 0 < Z) :
    let V := 2*(d+a)*Y
    let U := Real.exp (d*L*Y*p+K*Y+ε*R)
    let A := Real.exp (a*L*Y*p+K*Y+ε*R)
    |Real.log Z - V*t*p| ≤ ε*R → 0 ≤ P*Q →
    Real.sqrt (P*Q) ≤ Real.exp (ε*R) *
      (Real.exp (2*V*g*p+M*g+ε*R) * ((U*U)*(A*A))^2) →
    P*Q ≤ Z^2 * Real.exp (16*K*Y+2*M*g+22*ε*R) := by
  dsimp only
  intro herr hPQ hbound
  let V := 2*(d+a)*Y
  let U := Real.exp (d*L*Y*p+K*Y+ε*R)
  let A := Real.exp (a*L*Y*p+K*Y+ε*R)
  have hcombine : Real.exp (ε*R) *
      (Real.exp (2*V*g*p+M*g+ε*R) * ((U*U)*(A*A))^2) =
      Real.exp (V*t*p + (8*K*Y+M*g+10*ε*R)) := by
    simp only [U, A, ← Real.exp_add, ← Real.exp_natCast_mul, Nat.cast_ofNat]
    congr 1
    dsimp [V]
    rw [ht]
    ring
  have hlog : V*t*p ≤ Real.log Z + ε*R := by linarith only [(abs_le.mp herr).1]
  have hsqrt : Real.sqrt (P*Q) ≤ Z * Real.exp (8*K*Y+M*g+11*ε*R) := by
    calc
      _ ≤ Real.exp (V*t*p + (8*K*Y+M*g+10*ε*R)) := hbound.trans_eq hcombine
      _ ≤ Real.exp (Real.log Z + (8*K*Y+M*g+11*ε*R)) :=
        Real.exp_le_exp.mpr (by linarith only [hlog])
      _ = _ := by rw [Real.exp_add, Real.exp_log hZ]
  calc
    P*Q = (Real.sqrt (P*Q))^2 := (Real.sq_sqrt hPQ).symm
    _ ≤ (Z * Real.exp (8*K*Y+M*g+11*ε*R))^2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    _ = _ := by
      rw [mul_pow, ← Real.exp_natCast_mul]
      congr 2
      push_cast
      ring

theorem account (d a b t R : ℕ+) (L g : ℕ) {p K M ε Z P Q : ℝ}
    (ht : t.val = 2*L+2*g) (hZ : 0 < Z) :
    let W := (2*d+2*a : ℕ+).val
    let Y := (2*b+2*b : ℕ+).val
    let V : ℝ := (W:ℝ)*Y
    let U := Real.exp (d.val*(L:ℝ)*Y*p+K*Y+ε*R.val)
    let A := Real.exp (a.val*(L:ℝ)*Y*p+K*Y+ε*R.val)
    |Real.log Z - V*t.val*p| ≤ ε*R.val → 0 ≤ P*Q →
    Real.sqrt (P*Q) ≤ Real.exp (ε*R.val) *
      (Real.exp (2*V*g*p+M*g+ε*R.val) * ((U*U)*(A*A))^2) →
    P*Q ≤ Z^2 * Real.exp (64*K*b.val+2*M*g+22*ε*R.val) := by
  have ht' : (t.val:ℝ) = 2*(L:ℝ)+2*(g:ℝ) := by exact_mod_cast ht
  have hW : ((2*d+2*a : ℕ+).val : ℝ) = 2*(d.val:ℝ)+2*(a.val:ℝ) := by
    change ((2*d.val+2*a.val : ℕ) : ℝ) = _
    push_cast
    rfl
  have hY : ((2*b+2*b : ℕ+).val : ℝ) = 4*(b.val:ℝ) := by
    change ((2*b.val+2*b.val : ℕ) : ℝ) = _
    push_cast
    ring
  have h := scalar_account (d := (d.val:ℝ)) (a := (a.val:ℝ)) (Y := 4*(b.val:ℝ))
    (R := (R.val:ℝ)) (p := p) (K := K) (M := M) (ε := ε) (P := P) (Q := Q) ht' hZ
  have hv : (2*(d.val:ℝ)+2*(a.val:ℝ))*(4*(b.val:ℝ)) =
      2*((d.val:ℝ)+(a.val:ℝ))*(4*(b.val:ℝ)) := by ring
  dsimp only at h ⊢
  intro herr hPQ hbound
  rw [hW, hY, hv] at herr hbound
  refine (h herr hPQ hbound).trans_eq ?_
  congr 2
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
