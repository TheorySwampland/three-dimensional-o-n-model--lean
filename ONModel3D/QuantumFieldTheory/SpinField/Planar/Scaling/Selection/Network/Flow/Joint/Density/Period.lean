module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Test

/-! The direction fixed by the magnetic period is fixed by the
one-step carry itself. A unipotent operator has no other periodic vectors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period
open scoped Matrix

variable {J R ι : Type} [CommRing J] [Algebra ℝ J] [CommRing R] [Algebra ℝ R]
    [Fintype ι] [DecidableEq ι] {l m : ℕ}

omit [Algebra ℝ J] in
private theorem increment {A : Matrix ι ι J} {v : ι → J}
    (h : A *ᵥ (A *ᵥ v - v) = A *ᵥ v - v) (k : ℕ) :
    A^k *ᵥ v = v + k • (A *ᵥ v - v) := by
  induction k with
  | zero => rw [pow_zero,Matrix.one_mulVec,zero_smul,add_zero]
  | succ k ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec,ih,Matrix.mulVec_add,Matrix.mulVec_smul,h,
      succ_nsmul,add_comm (k • _),← add_assoc,add_comm v (A *ᵥ v - v),sub_add_cancel]

theorem unipotent_fixed {A : Matrix ι ι J} {v : ι → J} (hl : 0 < l)
    (hp : A^l *ᵥ v = v) (hn : (A-1)^m *ᵥ v = 0) : A *ᵥ v = v := by
  induction m generalizing v with
  | zero =>
    rw [pow_zero,Matrix.one_mulVec] at hn
    rw [hn,Matrix.mulVec_zero]
  | succ m ih =>
    rw [pow_succ,← Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec] at hn
    have ht : A^l *ᵥ (A *ᵥ v - v) = A *ᵥ v - v := by
      rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,← pow_succ,pow_succ',
        ← Matrix.mulVec_mulVec,hp]
    have he := increment (ih ht hn) l
    rw [hp,← Nat.cast_smul_eq_nsmul ℝ] at he
    have hz : (l : ℝ) • (A *ᵥ v - v) = 0 := add_left_cancel (he.symm.trans (add_zero v).symm)
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hl.ne'))

omit [Algebra ℝ R] in
private theorem inverse_power {A P : Matrix ι ι R} (h : A * P = 1) (k : ℕ) :
    A^k * P^k = 1 := by
  induction k with
  | zero => rw [pow_zero,pow_zero,mul_one]
  | succ k ih =>
    rw [pow_succ,pow_succ' P,mul_assoc,← mul_assoc A,h,one_mul,ih]

theorem carry_fixed (π : R →ₐ[ℝ] J) {A P W B : Matrix ι ι R} {ξ : ι → J}
    (hl : 0 < l) (hn : (A-1)^m = 0) (hP : A*P = 1) {k : ℕ}
    (hw : P^l * W = W * B^k) (hξ : π.toRingHom.mapMatrix B *ᵥ ξ = ξ) :
    π.toRingHom.mapMatrix A *ᵥ (π.toRingHom.mapMatrix W *ᵥ ξ) = π.toRingHom.mapMatrix W *ᵥ ξ := by
  have ht : π.toRingHom.mapMatrix (P^l) *ᵥ (π.toRingHom.mapMatrix W *ᵥ ξ) =
      π.toRingHom.mapMatrix W *ᵥ ξ := by
    rw [← Letter.Period.Mark.action,hw,Letter.Period.Mark.action,stable π hξ]
  refine unipotent_fixed (m := m) hl ?_ ?_
  · rw [← map_pow]
    conv_lhs => arg 2; rw [← ht]
    rw [← Letter.Period.Mark.action,inverse_power hP,map_one,Matrix.one_mulVec]
  · have he := congrArg π.toRingHom.mapMatrix hn
    rw [map_pow,map_sub,map_one,map_zero] at he
    rw [he,Matrix.zero_mulVec]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
