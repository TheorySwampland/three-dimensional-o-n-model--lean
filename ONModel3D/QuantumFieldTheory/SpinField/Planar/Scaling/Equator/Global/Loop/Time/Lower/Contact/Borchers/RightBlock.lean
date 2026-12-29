module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Borchers.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Projection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Center

/-! Restriction to the independent summand preserves products and the relevant commutations under translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting

open UniqueCFT.Entropy.PulseWord.Algebra UniqueCFT.Geometry.Wedge
open Borchers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def rightBlock (R : Carrier H →L[ℂ] Carrier H) : Product H →L[ℂ] Product H :=
  rightOut.comp (R.comp right)

theorem rightBlock_apply (R : Carrier H →L[ℂ] Carrier H) (x : Product H) :
    rightBlock R x = rightOut (R (right x)) := rfl

variable [CompleteSpace H] {A B A' B' : VonNeumannAlgebra H} {h : Apart A B} {h' : Apart A' B'}
  {R S P Z : Carrier H →L[ℂ] Carrier H}

theorem right_rightBlock (hR : R ∈ coupled h) (x : Product H) :
    right (rightBlock R x) = R (right x) :=
  keep_right hR x

theorem rightBlock_mul (hR : R ∈ coupled h) (hS : S ∈ coupled h) :
    rightBlock (R*S) = rightBlock R * rightBlock S := by
  apply ContinuousLinearMap.ext
  intro x
  have he : right (rightBlock (R*S) x) = right (rightBlock R (rightBlock S x)) := by
    rw [right_rightBlock (mul_mem hR hS),right_rightBlock hR,right_rightBlock hS,mul_apply_eq_comp]
  change rightBlock (R*S) x = rightBlock R (rightBlock S x)
  simpa only [right_out] using congrArg rightOut he

theorem rightBlock_star (hR : R ∈ coupled h) : star (rightBlock R) = rightBlock (star R) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  calc
    inner ℂ y ((star (rightBlock R)) x) = inner ℂ (rightBlock R y) x := by
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    _ = inner ℂ (R (right y)) (right x) := by rw [← right_inner, right_rightBlock hR]
    _ = inner ℂ (right y) ((star R) (right x)) := by
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    _ = _ := by rw [← right_rightBlock (star_mem hR),right_inner]

theorem rightBlock_projection (hR : R ∈ coupled h) (hp : IsStarProjection R) :
    IsStarProjection (rightBlock R) := by
  constructor
  · show rightBlock R * rightBlock R = rightBlock R
    rw [← rightBlock_mul hR hR,hp.isIdempotentElem]
  · show star (rightBlock R) = rightBlock R
    rw [rightBlock_star hR,hp.isSelfAdjoint.star_eq]

theorem rightBlock_commute (hR : R ∈ coupled h) {Y : Product H →L[ℂ] Product H}
    (hs : ∀ a ∈ A, ∀ b ∈ B, Commute Y (rep a b)) : Commute Y (rightBlock R) := by
  have hY : block 0 Y ∈ (coupled h).commutant := by
    apply mem_dual
    intro a ha b hb
    rw [Commute,SemiconjBy,tag,block_mul,block_mul,mul_zero,zero_mul,(hs a ha b hb).eq]
  exact commute_right (VonNeumannAlgebra.mem_commutant_iff.mp hY R hR).symm

theorem rightBlock_translate_commute (V : Flow (Motion H)) (t : ℝ)
    (hZ : Z ∈ coupled h) (hP : P ∈ (coupled h').commutant)
    (ha : ∀ a ∈ A, translate V t a ∈ A') (hb : ∀ b ∈ B, translate V t b ∈ B') :
    Commute (rightBlock P) (translate (productFlow V) t (rightBlock Z)) := by
  let e := translate (productFlow V) t
  have hs (a : H →L[ℂ] H) (hA : a ∈ A) (b : H →L[ℂ] H) (hB : b ∈ B) :
      Commute (e.symm (rightBlock P)) (rep a b) := by
    have hc := VonNeumannAlgebra.mem_commutant_iff.mp hP _
      (mem_coupled h' (ha a hA) (hb b hB))
    have ht : Commute (rightBlock P) (rep (translate V t a) (translate V t b)) :=
      (commute_right (a := translate V t a * translate V t b) hc).symm
    rw [← translate_rep] at ht
    have he : Commute (rightBlock P) (e (rep a b)) := ht
    simpa only [StarAlgEquiv.symm_apply_apply] using he.map e.symm
  simpa only [StarAlgEquiv.apply_symm_apply] using (rightBlock_commute hZ hs).map e

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting
end
