module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion.Family
public import NonzeroQFT.InsertionRealFrame
public import NonzeroQFT.AngularLinkOperatorReal

/-! The three delayed translations are contractive holomorphic functions of the rotation angle. At real angles they move the actual harmonic point vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle

open Filter MeasureTheory QFTInfra.Foundation Set
open Insertion (Tag eval vector Family)
open Half (Space gram axis)
open Critical.Rotation (PlaneInvariant Positive Spaced Start chart mirrorPair
  chart_injective prepend chainLabels)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror planeConfigRotation
  planeRotation rotationConfigEquiv_apply AngularOrderedSplit)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l n : ℕ}
  {i j : Fin 3} {x : Config 2 k} {y : Config 2 l} {t r γ w θ : ℝ}

open NonzeroQFT
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateTubeMargin twoPointTubeCoordinates angularLinkPoint angularLinkPoint_ofReal
    angularLinkDelay angularLinkDelay_le angularTubeDelay_margin_pos_of_height
    differentiable_angularLinkPoint)
open Critical.Rotation (displacement axis_forward)
variable [f.NeBot] (h : Limit.Joint ν η f v)

def physical (i : Fin 3) (z : Fin 3 → ℂ) := Half.tube h i (twoPointTubeCoordinates i z)

def offset (i : Fin 3) (d : Point 2) (hd : 0 ≤ d i) : Half.Offset (axis i) :=
  displacement (axis_forward i) d hd

theorem physical_translate (d : Point 2) (hd : 0 ≤ d i) :
    physical h i (fun a => (d a : ℂ)) = Half.translate h (offset i d hd) := by
  rw [physical,← realTranslationPoint_physicalRealTranslation _ _ hd,Half.tube_real,Half.orbit]
  apply congrArg (Half.translate h)
  apply Subtype.ext
  rw [Half.path_val i (NNReal.coe_nonneg _)]
  exact coordinatePacketTransverse_physicalRealTranslation i d hd

theorem physical_adjoint (d : Point 2) (hd : 0 ≤ d i)
    (hd' : 0 ≤ (-(coordinateFieldMirror i).reflect d) i) :
    (physical h i (fun a => (d a : ℂ))).adjoint =
      physical h i (fun a => ((-(coordinateFieldMirror i).reflect d) a : ℂ)) := by
  rw [physical_translate h _ hd,physical_translate h _ hd',
    ← ContinuousLinearMap.star_eq_adjoint,Half.translate_star]
  rfl

def link (i j : Fin 3) (D : AngularOrderedSplit k) (t : ℝ) (a : Fin 3) (z : ℂ) :=
  Half.tube h i (angularLinkPoint i j (D.link a) (angularLinkDelay t a) z)

theorem link_bound (i j : Fin 3) (D : AngularOrderedSplit k) (t : ℝ) (a : Fin 3) (z : ℂ) :
    ‖link h i j D t a z‖ ≤ 1 := Half.tube_contracts h i _

theorem link_diff (hij : i ≠ j) (D : AngularOrderedSplit k) (a : Fin 3) (z : ℂ)
    {B : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t)
    (hgap : γ ≤ D.linkAt i j z.re a i) (hb : |z.im| ≤ B)
    (htb : t ≤ γ/2 * Real.exp (-B)) : DifferentiableAt ℂ (link h i j D t a) z := by
  have hm : 0 < coordinateTubeMargin 0 (angularLinkPoint i j (D.link a) (angularLinkDelay t a) z) := by
    have hh := angularTubeDelay_margin_pos_of_height hij (D.link a) z.re z.im
      (angularLinkDelay t a) hγ hgap hb ((angularLinkDelay_le ht a).trans htb)
    rw [Complex.re_add_im] at hh
    exact hh
  have ho : IsOpen {x | 0 < coordinateTubeMargin 0 x} :=
    isOpen_lt continuous_const continuous_spectralTubeMargin
  exact ((Half.tube_diff h i).differentiableAt (ho.mem_nhds hm)).comp z
    (differentiable_angularLinkPoint i j _ _ z)

theorem link_real (hij : i ≠ j) (D : AngularOrderedSplit k) (t : ℝ) (a : Fin 3) (s : ℝ) :
    link h i j D t a s = physical h i (fun b => (D.realLink i j s t a b : ℂ)) := by
  rw [link,angularLinkPoint_ofReal hij]
  rfl

theorem move (d : Point 2) (hd : 0 ≤ d i) (a : Fin k → Tag) (hx : Positive i x) :
    physical h i (fun j => (d j : ℂ)) (vector h i a x) =
      vector h i a (fun j => x j + d) := by
  rw [physical_translate h _ hd,Insertion.vector_eq h _ hx,
    Insertion.vector_eq h _ (hx.shift hd),Half.translate_vector]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle
end
