module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Product
public import UniqueCFT.Entropy.WordStrong

/-! The joint and independent representations act on two orthogonal summands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Splitting

open UniformSpace
open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Carrier (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  WithLp 2 (H × Product H)

def origin (x : H) (y : Product H) : Carrier H := WithLp.toLp 2 (x,y)

def left : H →L[ℂ] Carrier H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H (Product H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ H (Product H))

def right : Product H →L[ℂ] Carrier H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H (Product H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ H (Product H))

def leftOut : Carrier H →L[ℂ] H := WithLp.fstL 2 ℂ H (Product H)

def rightOut : Carrier H →L[ℂ] Product H := WithLp.sndL 2 ℂ H (Product H)

theorem left_out (x : H) : leftOut (left x) = x := rfl

theorem right_out (x : Product H) : rightOut (right x) = x := rfl

theorem resolve (x : Carrier H) : x = left x.fst + right x.snd := by
  apply WithLp.ofLp_injective 2
  change (x.fst,x.snd) = (x.fst+0,0+x.snd)
  rw [add_zero,zero_add]

theorem left_inner (x y : H) : inner ℂ (left x) (left y) = inner ℂ x y := by
  rw [WithLp.prod_inner_apply]
  change inner ℂ x y + inner ℂ (0 : Product H) 0 = _
  rw [inner_zero_right,add_zero]

theorem right_inner (x y : Product H) : inner ℂ (right x) (right y) = inner ℂ x y := by
  rw [WithLp.prod_inner_apply]
  change inner ℂ (0 : H) 0 + inner ℂ x y = _
  rw [inner_zero_right,zero_add]

def block (a : H →L[ℂ] H) (b : Product H →L[ℂ] Product H) :
    Carrier H →L[ℂ] Carrier H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H (Product H)).symm.toContinuousLinearMap.comp
    ((a.prodMap b).comp (WithLp.prodContinuousLinearEquiv 2 ℂ H (Product H)).toContinuousLinearMap)

theorem block_apply (a : H →L[ℂ] H) (b : Product H →L[ℂ] Product H) (x : Carrier H) :
    block a b x = origin (a x.fst) (b x.snd) := rfl

theorem block_left (a : H →L[ℂ] H) (b : Product H →L[ℂ] Product H) (x : H) :
    block a b (left x) = left (a x) := by
  change origin (a x) (b 0) = _
  rw [map_zero]
  rfl

theorem block_right (a : H →L[ℂ] H) (b : Product H →L[ℂ] Product H) (y : Product H) :
    block a b (right y) = right (b y) := by
  change origin (a 0) (b y) = _
  rw [map_zero]
  rfl

theorem block_mul (a c : H →L[ℂ] H) (b d : Product H →L[ℂ] Product H) :
    block a b * block c d = block (a*c) (b*d) := rfl

theorem block_star [CompleteSpace H] (a : H →L[ℂ] H) (b : Product H →L[ℂ] Product H) :
    star (block a b) = block (star a) (star b) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  exact congrArg₂ (· + ·) (ContinuousLinearMap.adjoint_inner_left a y.fst x.fst).symm
    (ContinuousLinearMap.adjoint_inner_left b y.snd x.snd).symm

def live (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Carrier H →L[ℂ] Carrier H := block 1 0

def copy (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Carrier H →L[ℂ] Carrier H := block 0 1

theorem live_copy : live H + copy H = 1 := by
  apply ContinuousLinearMap.ext
  exact fun x => (resolve x).symm

end Splitting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
