module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Turn
public import NonzeroQFT.EuclideanPullback

/-! A detector tests a single real magnetic component. Only its
finite orbit under a color exchange, the central reflection and the
four rotations in the translation plane is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

open Scaling.Collision
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationPointEquiv)

variable {μ : FieldLaw 2}

def probe (hm : HasProducts μ) (f g : RealTest) (i : Fin 2) : Space μ :=
  Law.product hm ![componentTest i f, componentTest i g]

def neutral (hm : HasProducts μ) (f g : RealTest) : Space μ :=
  ∑ i : Fin 2, probe hm f g i

def frame (i : Fin 4) (s : Bool) : Tensor :=
  if s then -Positive.turn i else Positive.turn i

theorem frame_orthogonal (i : Fin 4) (s : Bool) :
    (frame i s).transpose * frame i s = 1 := by
  cases s <;> simp [frame, Positive.turn_orthogonal]

theorem frame_reverse (i : Fin 4) (s : Bool) :
    (frame i s).transpose.transpose * (frame i s).transpose = 1 := by
  rw [Matrix.transpose_transpose]
  exact mul_eq_one_comm.mp (frame_orthogonal i s)

def move (x : Point 2) (i : Fin 4) (s : Bool) (y : Point 2) : Point 2 :=
  (frame i s).mulVec (y - x) + x

def moved (x : Point 2) (i : Fin 4) (s : Bool) (f : RealTest) : RealTest :=
  (SchwartzMap.compSubConstCLM ℝ x) ((SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (rotationPointEquiv (frame i s).transpose (frame_reverse i s)))
      ((SchwartzMap.compSubConstCLM ℝ (-x)) f))

theorem moved_apply (x : Point 2) (i : Fin 4) (s : Bool) (f : RealTest) (y : Point 2) :
    moved x i s f (move x i s y) = f y := by
  change f ((frame i s).transpose.mulVec (move x i s y - x) - -x) = _
  rw [move, add_sub_cancel_right, Matrix.mulVec_mulVec, frame_orthogonal,
    Matrix.one_mulVec, sub_neg_eq_add, sub_add_cancel]

def oriented (hm : HasProducts μ) (x : Point 2) (f g : RealTest) (i : Fin 4) (s : Bool) :
    Space μ :=
  neutral hm (moved x i s f) (moved x i s g)

/-- Only the indicated inner products enter the estimate. The
hypotheses can be verified before taking a radial completion. -/
structure Symmetry (hm : HasProducts μ) (x : Point 2) (f g : RealTest) (k : Fin 3)
    (P : Space μ) : Prop where
  color : ⟪P,probe hm f g 0⟫ = ⟪P,probe hm f g 1⟫
  even : k = 0 → ⟪P,oriented hm x f g 0 true⟫ = ⟪P,neutral hm f g⟫
  odd : k = 1 → ⟪P,oriented hm x f g 0 true⟫ = -⟪P,neutral hm f g⟫
  cubic : k = 0 → (∑ i : Fin 4, (⟪P,oriented hm x f g i false⟫ +
    ⟪P,oriented hm x f g i true⟫)) = 0
  centered : k = 2 → ⟪Law.constant μ,P⟫ = 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net
end
