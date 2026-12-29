module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Split.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Product
public import UniqueCFT.Entropy.TypeI.Resolution

/-! Matrix units acting on the second leg have full support.
Commuting with each unit forces the operator to act on the first leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting

open InnerProductSpace UniqueCFT.Entropy.TypeI

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem first_adjoint_pair (x y z : H) :
    (first y).adjoint (pair x z) = inner ℂ y z • x := by
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right,first_apply,inner_pair,inner_smul_right,mul_comm]

private theorem diagonal (b : HilbertBasis ι ℂ H) (i : ι) :
    rep 1 ((matrixUnits b).e i i) = (first (b i)).comp (first (b i)).adjoint := by
  apply ext_rep
  intro x y
  rw [rep_pair,one_apply_eq_self,matrix_apply,ContinuousLinearMap.comp_apply,
    first_adjoint_pair,map_smul,first_apply,← second_apply,map_smul,second_apply]

def tensorUnits (b : HilbertBasis ι ℂ H) : Units (Product H) ι where
  e i j := rep 1 ((matrixUnits b).e i j)
  mul i j k := by rw [rep_mul,one_mul,(matrixUnits b).mul]
  zero i j k l h := by
    rw [rep_mul,(matrixUnits b).zero i j k l h]
    apply ext_rep
    intro x y
    rw [rep_pair,zero_apply,← second_apply,map_zero,zero_apply]
  adj i j := by rw [rep_star,star_one,(matrixUnits b).adj]
  total x := by
    apply resolution (fun i => rep 1 ((matrixUnits b).e i i))
    · intro i
      rw [rep_star,star_one,(matrixUnits b).adj]
    · intro i
      rw [rep_mul,one_mul,(matrixUnits b).mul]
    · intro i j h
      rw [rep_mul,(matrixUnits b).zero i i j j h]
      apply ext_rep
      intro u v
      rw [rep_pair,zero_apply,← second_apply,map_zero,zero_apply]
    · intro z hz
      apply ext_pair
      intro u v
      have hb (i : ι) : inner ℂ z (pair u (b i)) = 0 := by
        let p := rep (1 : H →L[ℂ] H) ((matrixUnits b).e i i)
        have he : p (pair u (b i)) = pair u (b i) := by
          change rep 1 ((matrixUnits b).e i i) (pair u (b i)) = pair u (b i)
          rw [rep_pair,one_apply_eq_self,matrix_on_basis]
        have hp : p.adjoint = p := by
          change (rep 1 ((matrixUnits b).e i i)).adjoint = rep 1 ((matrixUnits b).e i i)
          rw [← ContinuousLinearMap.star_eq_adjoint,rep_star,star_one,(matrixUnits b).adj]
        calc
          _ = inner ℂ z (p (pair u (b i))) := by rw [he]
          _ = inner ℂ (p.adjoint z) (pair u (b i)) :=
            (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
          _ = 0 := by rw [hp,hz,inner_zero_left]
      have hs := (b.hasSum_repr v).mapL ((innerSL ℂ z).comp (second u))
      simp only [ContinuousLinearMap.comp_apply,map_smul,second_apply,
        innerSL_apply_apply,hb,smul_zero] at hs
      simpa only [inner_zero_left] using hs.unique hasSum_zero

theorem tensorInvariant_first (b : HilbertBasis ι ℂ H) (j : ι)
    {T : Product H →L[ℂ] Product H} (hT : (tensorUnits b).Invariant T) :
    ∃ c : H →L[ℂ] H, T = rep c 1 := by
  let c := (first (b j)).adjoint.comp (T.comp (first (b j)))
  refine ⟨c,ext_rep (fun x y => ?_)⟩
  have hj (x : H) : T (pair x (b j)) = pair (c x) (b j) := by
    have h := DFunLike.congr_fun (hT j j).eq (pair x (b j))
    change T (rep 1 ((matrixUnits b).e j j) (pair x (b j))) =
      rep 1 ((matrixUnits b).e j j) (T (pair x (b j))) at h
    rw [rep_pair,one_apply_eq_self,matrix_on_basis,diagonal] at h
    exact h
  have hi (i : ι) : T (pair x (b i)) = rep c 1 (pair x (b i)) := by
    have h := DFunLike.congr_fun (hT i j).eq (pair x (b j))
    change T (rep 1 ((matrixUnits b).e i j) (pair x (b j))) =
      rep 1 ((matrixUnits b).e i j) (T (pair x (b j))) at h
    rw [rep_pair,one_apply_eq_self,matrix_on_basis,hj,rep_pair,
      one_apply_eq_self,matrix_on_basis] at h
    rwa [rep_pair,one_apply_eq_self]
  have h := hilbert_basis_ext b (a := T.comp (second x)) (c := (rep c 1).comp (second x)) hi
  exact DFunLike.congr_fun h y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting
end
