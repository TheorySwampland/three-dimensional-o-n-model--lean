module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle.End
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Middle
public import NonzeroQFT.AngularPhysicalBounds

/-! The two endpoint packets extend to a common vertical strip, uniformly in height. The endpoint order is strictly smaller than the order to be rotated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle

open Filter MeasureTheory QFTInfra.Foundation Set
open Insertion (Tag eval vector Family)
open Half (Space gram)
open Critical.Rotation (PlaneInvariant Positive Spaced Start chart mirrorPair
  chart_injective prepend chainLabels)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror planeConfigRotation
  planeRotation rotationConfigEquiv_apply AngularOrderedSplit)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l n : ℕ}
  {i j : Fin 3} {x : Config 2 k} {y : Config 2 l} {t r γ w θ : ℝ}

open Critical.Rotation (leftLabels rightLabels middleLabel positive_of_margin)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS (AngularPhysicalMargin)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (angularLinkDelay angularLinkDelay_le)
variable [f.NeBot]

structure Ends (h : Limit.Joint ν η f v) (i : Fin 3) (j : Fin 3) (D : AngularOrderedSplit k)
    (a : Fin (2*k+2) → Tag) (w : ℝ) where
  L : ℂ → Space h i
  R : ℂ → Space h i
  C : ℝ
  bound : 1 ≤ C
  left : ∀ z : ℂ, |z.re| < w → DifferentiableAt ℂ L z ∧ ‖L z‖ ≤ C
  right : ∀ z : ℂ, |z.re| < w → DifferentiableAt ℂ R z ∧ ‖R z‖ ≤ C
  left_real : ∀ x : ℝ, |x| < w → L x = vector h i (leftLabels a) (D.leftAt i j x)
  right_real : ∀ x : ℝ, |x| < w → R x = vector h i (rightLabels a) (D.rightAt i j x)

theorem ends (h : Limit.Joint ν η f v)
    (hi : PlaneInvariant (realKernel ν f v) (2*k)) (hij : i ≠ j) (D : AngularOrderedSplit k)
    (a : Fin (2*k+2) → Tag) (hw : 0 < w) (hγ : 0 < γ)
    (hs : AngularPhysicalMargin D i j (2*w) γ) : Nonempty (Ends h i j D a w) := by
  have hL (x : ℝ) (hx : x ∈ Ioo (-(2*w)) (2*w)) :
      Positive i (planeConfigRotation i j hij x D.left) := by
    have hy : -x ∈ Icc (-(2*w)) (2*w) := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have hh := positive_of_margin hγ (hs _ hy).2.1
    unfold AngularOrderedSplit.leftAt at hh
    rw [neg_neg] at hh
    exact hh
  have hR (x : ℝ) (hx : x ∈ Ioo (-(2*w)) (2*w)) :
      Positive i (planeConfigRotation i j hij x D.right) :=
    positive_of_margin hγ (hs _ (Ioo_subset_Icc_self hx)).2.2.1
  have hl := (angleGram h hi hij (leftLabels a) D.left (by positivity) hL).reverse
  have hr := angleGram h hi hij (rightLabels a) D.right (by positivity) hR
  obtain ⟨L,A,hA,hL',hLr⟩ := hl.bounded_extension hw
  obtain ⟨R,B,_,hR',hRr⟩ := hr.bounded_extension hw
  exact ⟨⟨L,R,max A B,hA.trans (le_max_left _ _),
    fun z hz => ⟨(hL' z hz).1,(hL' z hz).2.trans (le_max_left _ _)⟩,
    fun z hz => ⟨(hR' z hz).1,(hR' z hz).2.trans (le_max_right _ _)⟩,hLr,hRr⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle
end
