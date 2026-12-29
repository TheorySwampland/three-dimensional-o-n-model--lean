module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Product
public import UniqueCFT.Geometry.Wedge.Flow
public import UniqueCFT.Geometry.Wedge.Conjugate

/-! If both tensor legs are fixed, the two slices lie in the respective vacuum lines. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Borchers

open Splitting UniqueCFT.Geometry.Wedge ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem left_slice_pair (x y z : H) :
    (first y).adjoint (pair x z) = inner ℂ y z • x := by
  apply ext_inner_left ℂ
  intro w
  rw [adjoint_inner_right,first_apply,inner_pair,inner_smul_right,mul_comm]

private theorem right_slice_pair (x y z : H) :
    (second x).adjoint (pair z y) = inner ℂ x z • y := by
  apply ext_inner_left ℂ
  intro w
  rw [adjoint_inner_right,second_apply,inner_pair,inner_smul_right]

private theorem left_slice_rep (a : H →L[ℂ] H) (y : H) :
    (first y).adjoint.comp (rep a 1) = a.comp (first y).adjoint := by
  apply ext_rep
  intro x z
  rw [comp_apply,rep_pair,one_apply_eq_self,left_slice_pair,comp_apply,left_slice_pair,map_smul]

private theorem right_slice_rep (a : H →L[ℂ] H) (x : H) :
    (second x).adjoint.comp (rep 1 a) = a.comp (second x).adjoint := by
  apply ext_rep
  intro z y
  rw [comp_apply,rep_pair,one_apply_eq_self,right_slice_pair,comp_apply,right_slice_pair,map_smul]

theorem fixed_of_legs (U : Flow (Motion H)) {Ω : H}
    (hu : ∀ x : H, (∀ t : ℝ, U t x = x) → x = inner ℂ Ω x • Ω) {v : Product H}
    (hl : ∀ t : ℝ, rep (↑(U t) : H →L[ℂ] H) 1 v = v)
    (hr : ∀ t : ℝ, rep 1 (↑(U t) : H →L[ℂ] H) v = v) :
    v = inner ℂ (pair Ω Ω) v • pair Ω Ω := by
  have hleft (y : H) : (first y).adjoint v = inner ℂ Ω ((first y).adjoint v) • Ω := by
    apply hu
    intro t
    have he := DFunLike.congr_fun (left_slice_rep (↑(U t) : H →L[ℂ] H) y) v
    change (first y).adjoint (rep (↑(U t) : H →L[ℂ] H) 1 v) =
      U t ((first y).adjoint v) at he
    rw [hl t] at he
    exact he.symm
  have hright (x : H) : (second x).adjoint v = inner ℂ Ω ((second x).adjoint v) • Ω := by
    apply hu
    intro t
    have he := DFunLike.congr_fun (right_slice_rep (↑(U t) : H →L[ℂ] H) x) v
    change (second x).adjoint (rep 1 (↑(U t) : H →L[ℂ] H) v) =
      U t ((second x).adjoint v) at he
    rw [hr t] at he
    exact he.symm
  have hL (x y : H) : inner ℂ (pair x y) v = inner ℂ x Ω * inner ℂ (pair Ω y) v := by
    calc
      _ = inner ℂ x ((first y).adjoint v) := (adjoint_inner_right (first y) x v).symm
      _ = _ := by
        rw [hleft y,inner_smul_right,adjoint_inner_right,first_apply,mul_comm]
  have hR (x y : H) : inner ℂ (pair x y) v = inner ℂ y Ω * inner ℂ (pair x Ω) v := by
    calc
      _ = inner ℂ y ((second x).adjoint v) := (adjoint_inner_right (second x) y v).symm
      _ = _ := by
        rw [hright x,inner_smul_right,adjoint_inner_right,second_apply,mul_comm]
  apply ext_pair
  intro x y
  have he : inner ℂ (pair x y) v =
      inner ℂ (pair x y) (inner ℂ (pair Ω Ω) v • pair Ω Ω) := by
    rw [hL x y,hR Ω y,inner_smul_right,inner_pair]
    ac_rfl
  simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Borchers
end
