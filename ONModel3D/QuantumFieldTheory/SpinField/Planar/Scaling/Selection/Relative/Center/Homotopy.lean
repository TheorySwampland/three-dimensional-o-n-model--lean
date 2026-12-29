module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Homotopy.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Homotopy.Limit
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Algebraic fundamental theorem on the centering paths

Integrate at the same homotopy nodes after scaling the entire
interval. Its upper endpoint is the quadrature used on the chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} {f : ℝ → E}

def primitive (n : ℕ) (f : ℝ → E) (t : ℝ) : E :=
  t • Quadrature.integrate n (fun u => f (t*u))

theorem primitive_zero (n : ℕ) (f : ℝ → E) : primitive n f 0 = 0 := zero_smul _ _

theorem primitive_at_one (n : ℕ) (f : ℝ → E) :
    primitive n f 1 = Quadrature.integrate n f := by simp [primitive]

private theorem integrated {p : ℕ → E}
    (hp : ∀ t : ℝ, f t = ∑ k ∈ range (n+1), t^k • p k) (t : ℝ) :
    primitive n f t = ∑ k ∈ range (n+1), t^(k+1) • (((k:ℝ)+1)⁻¹ • p k) := by
  have he (s : ℝ) (_ : s ∈ Set.Ico (0:ℝ) 1) :
      f (t*s) = ∑ k ∈ range (n+1), s^k • (t^k • p k) := by
    rw [hp]
    exact sum_congr rfl fun k _ => by rw [mul_pow,smul_smul,mul_comm]
  rw [primitive,Quadrature.polynomial n _ (fun k => t^k • p k) he,Finset.smul_sum]
  exact sum_congr rfl fun k _ => by
    rw [smul_smul,smul_smul,smul_smul,pow_succ]
    congr 1
    ring

namespace Radial

theorem primitive (hf : Radial n f) : Radial (n+1) (Center.primitive n f) := by
  obtain ⟨p,hp⟩ := hf
  rw [funext (integrated hp)]
  refine sum _ ?_
  intro i hi
  exact power (Nat.succ_le_succ (mem_range_succ_iff.mp hi)) _

theorem primitive_one (hf : Radial n f) :
    Center.primitive n f 1 = Quadrature.integrate n f :=
  by
    obtain ⟨p,hp⟩ := hf
    rw [integrated hp 1,Quadrature.polynomial n _ p (fun t _ => hp t)]
    simp

theorem antiderivative (hf : Radial n f) (t : ℝ) : Center.velocity (Center.primitive n f) t = f t := by
  obtain ⟨p,hp⟩ := hf
  apply HasVelocity.eq
  intro φ
  have he := congrArg φ (hp t)
  rw [he,map_sum]
  simp only [integrated hp,map_sum,map_smul,smul_eq_mul]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hd := (hasDerivAt_pow (i+1) t).mul_const (((i:ℝ)+1)⁻¹ * φ (p i))
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
    show ((i:ℝ)+1)* t^i * (((i:ℝ)+1)⁻¹ * φ (p i)) = t^i * φ (p i) by field_simp] at hd
  exact hd

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end
