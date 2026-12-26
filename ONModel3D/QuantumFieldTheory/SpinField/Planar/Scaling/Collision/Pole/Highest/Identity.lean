module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Edge

/-! With one local negative insertion the edge bound has zero error
when the repeated positive label misses that insertion. Symmetry of the
top coefficient transfers the exact value to the other orientation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open List (replicate)

theorem highest_identity {F : Stable.Data Bool} {d : ℕ} {b : ℝ}
    (h : Stable.Result F) (hd : 2 ≤ d) (hb : 0 < b)
    (hc : ∀ p : List Bool, p.length = d → F p (replicate d true) = (b : ℂ))
    (hz : ∀ i, F (replicate (d+1) i) (false :: replicate d true) = 0)
    (hx : F [true] [false] = 1) (hy : F [false] [false] = 0) :
    Top.D F (false :: replicate d true) true false d 2 = 2 * (1 - (d : ℝ)⁻¹) * b := by
  have ha (x y z : Bool) (u : Fin d → Fin 3) :
      F (List.ofFn (![x,y,z] ∘ u)) (replicate d true) = (b : ℂ) :=
    hc _ List.length_ofFn
  have ht := Top.divides h.symmetric h.halfPlane (l := false) hb (ha true false true)
  have hk := Top.K_bound_three h.symmetric (ha false true false) (h.edge true false _ _)
  rw [hx, hy, Complex.one_re, Complex.zero_re, mul_one, mul_zero, abs_nonpos_iff,
    sub_eq_zero] at hk
  rw [ht.formula_K h.symmetric hd (hz true) (hz false) 2 (by omega),
    ht.symm h.symmetric hd (hz true) (hz false), hk, Nat.cast_two]
  have hp : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
