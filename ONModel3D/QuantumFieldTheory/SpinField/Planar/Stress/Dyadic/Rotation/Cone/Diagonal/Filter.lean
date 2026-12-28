module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Decay.Polynomial
public import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Applying the longitudinal filter to the moment tail

Move the start by two steps and precompose each transverse functional
with multiplication by the same bounded filter on the unit interval.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

open Filter
open scoped Topology

variable {c : Table}

private theorem wave_row {g : ℤ → ℝ} (hg : Summable g) (p : ℝ) :
    Summable (fun j => (g j : ℂ) * wave j p) := by
  refine Summable.of_norm_bounded hg.norm fun j => ?_
  rw [norm_mul, norm_wave, Complex.norm_real, mul_one]

theorem shifted (hc : ∀ i, Summable (c i)) (h : Tail c) :
    Tail (fun i j => difference (fun t => c t j) i) := by
  obtain ⟨N,B,V,hV,he⟩ := h
  let W := ContinuousLinearMap.mul ℂ C(UnitInterval,ℂ) (fourth 0)
  have hw (m : ℕ) : W (monomial m) = fourth m := by
    apply ContinuousMap.ext
    intro u
    change fourth 0 u * monomial m u = fourth m u
    rw [fourth_apply, fourth_apply, pow_zero, one_mul, mul_comm]
    rfl
  refine ⟨N+2, B*‖W‖, fun p => (V p).comp W, fun p =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hV p) (norm_nonneg W)), ?_⟩
  intro n p
  have hs (m : ℕ) : HasSum (fun j => (c ((N:ℤ)+m) j : ℂ) * wave j p) (V p (monomial m)) :=
    (he m p) ▸ (wave_row (hc _) p).hasSum
  have hd := ((((hs (n+4)).sub ((hs (n+3)).mul_left 4)).add
    ((hs (n+2)).mul_left 6)).sub ((hs (n+1)).mul_left 4)).add (hs n)
  simp only [ContinuousLinearMap.comp_apply, hw, fourth, map_add, map_sub, map_smul, smul_eq_mul]
  refine (hd.congr_fun ?_).tsum_eq
  intro j
  simp only [difference]
  push_cast
  rw [show (N:ℤ)+2+n+2 = N+((n:ℤ)+4) by omega,
    show (N:ℤ)+2+n+1 = N+((n:ℤ)+3) by omega,
    show (N:ℤ)+2+n-1 = N+((n:ℤ)+1) by omega,
    show (N:ℤ)+2+n-2 = N+(n:ℤ) by omega,
    show (N:ℤ)+2+n = N+((n:ℤ)+2) by omega]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
end
