module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Extract

/-! The forward powers are polynomial on every arithmetic progression, with degree bounded by the nilpotence order of the residue ideal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


open Matrix
open scoped Classical

variable {ι τ J : Type} [CommRing J] [Algebra ℝ J]
    [Fintype τ] [DecidableEq τ] {ρ : J →ₐ[ℝ] ℝ} {M : ℕ}
    {A T : Matrix τ τ J}

theorem nil_matrix (hρ : (RingHom.ker ρ.toRingHom)^M = ⊥)
    (h : ρ.toRingHom.mapMatrix A = 0) : A^M = 0 := by
  let I₀ := RingHom.ker ρ.toRingHom
  have hc (i j : τ) : A i j ∈ I₀ := congrFun (congrFun h i) j
  have hm (k : ℕ) (i j : τ) : (A^k) i j ∈ I₀ ^ k := by
    induction k generalizing j with
    | zero => rw [pow_zero,pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top
    | succ k ih =>
      rw [pow_succ,pow_succ,Matrix.mul_apply]
      exact Submodule.sum_mem _ fun l _ => Ideal.mul_mem_mul (ih l) (hc l j)
  ext i j
  have hv := hm M i j
  rw [show I₀ ^ M = ⊥ from hρ,Ideal.mem_bot] at hv
  exact hv

omit [Algebra ℝ J] in
theorem delta_forward (p m : ℕ) (T : Matrix τ τ J) (X : Matrix ι τ J) (v : τ → J) :
    (delta p)^[m] (forward T X v) = forward T X ((T^p-1)^m *ᵥ v) := by
  induction m with
  | zero => rw [Function.iterate_zero_apply,pow_zero,one_mulVec]
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ',← Matrix.mulVec_mulVec]
    funext n
    rw [delta,forward,forward,forward,pow_add,← Matrix.mulVec_mulVec,
      Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_sub,Matrix.mulVec_sub]

theorem polynomial_forward (hρ : (RingHom.ker ρ.toRingHom)^M = ⊥) (hA : A.map ρ = 1)
    (ht : A*T = 1) (p : ℕ) (X : Matrix ι τ J) (v : τ → J) :
    Polynomial p (forward T X v) := by
  have h₁ := congrArg ρ.toRingHom.mapMatrix ht
  change ρ.toRingHom.mapMatrix A = 1 at hA
  rw [map_mul,hA,one_mul,map_one] at h₁
  have hz : ρ.toRingHom.mapMatrix (T^p-1) = 0 := by
    rw [map_sub,map_pow,h₁,map_one,one_pow,sub_self]
  refine ⟨M,?_⟩
  rw [delta_forward,nil_matrix hρ hz,zero_mulVec]
  funext n
  rw [forward,mulVec_zero,mulVec_zero]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
