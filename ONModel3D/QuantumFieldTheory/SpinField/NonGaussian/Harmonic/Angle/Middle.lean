module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Middle

/-! Identify the real matrix element with the prescribed harmonic word by the existing middle-slot permutation and a single common translation. -/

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

open Critical.Rotation (leftLabels rightLabels middleLabel middle_labels reflect_symm)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (angularLinkDelay angularMiddleIndex)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS (insertionPointCenters)
variable [f.NeBot] (h : Limit.Joint ν η f v)

theorem left_link
    (hij : i ≠ j) (D : AngularOrderedSplit k) (a : Fin k → Tag) {θ t : ℝ}
    (hp : Positive i (D.leftAt i j θ)) (hgap : angularLinkDelay t 0 ≤ D.linkAt i j θ 0 i) :
    (link h i j D t 0 θ).adjoint (vector h i a (D.leftAt i j θ)) =
      vector h i a (D.linkedLeft i j θ t) := by
  have hd := D.realLink_time_nonneg i j θ t 0 hgap
  have hd' := D.realLink_adjoint_time_nonneg i j θ t 0 hgap
  rw [link_real h hij,physical_adjoint h _ hd hd',move h _ hd' a hp]
  rfl

theorem right_link
    (hij : i ≠ j) (D : AngularOrderedSplit k) (a : Fin k → Tag) {θ t : ℝ}
    (hp : Positive i (D.rightAt i j θ)) (hgap : angularLinkDelay t 2 ≤ D.linkAt i j θ 2 i) :
    link h i j D t 2 θ (vector h i a (D.rightAt i j θ)) =
      vector h i a (D.linkedRight i j θ t) := by
  rw [link_real h hij,move h _ (D.realLink_time_nonneg i j θ t 2 hgap) a hp]
  rfl

include h in
theorem rearrange
    (hij : i ≠ j) (D : AngularOrderedSplit k) (a : Fin (2*k+2) → Tag)
    (hx : D.middleGramCenters i j θ t ∈ chart ((1+k)+(1+k))) :
    eval ν f v (a ∘ angularMiddleIndex k) (D.middleGramCenters i j θ t) =
      eval ν f v a (planeConfigRotation i j hij θ (D.reconstruct i)) := by
  let e := angularMiddleIndex k
  let v := D.middleGramAnchor i j θ t
  have he := Insertion.reorder h e.symm (a ∘ e) (chart_injective (Critical.Vacuum.chart_add v hx))
  rw [Insertion.move h _ (chart_injective hx) v] at he
  have ha : (a ∘ e) ∘ e.symm = a := funext fun u => by simp
  have hx' : (fun p => D.middleGramCenters i j θ t p + v) ∘ e.symm =
      planeConfigRotation i j hij θ (D.reconstruct i) := by
    rw [show (fun p => D.middleGramCenters i j θ t p + v) = _ from
      D.middleGramCenters_add_anchor_rotate hij θ t]
    funext p
    simp [planeConfigRotation,rotationConfigEquiv_apply,e]
  rw [ha,hx'] at he
  exact he.symm

theorem middle
    (hij : i ≠ j) (D : AngularOrderedSplit k) (a : Fin (2*k+2) → Tag)
    (ht : 0 < t) (hgap : angularLinkDelay t 1 ≤ D.linkAt i j θ 1 i)
    (hL : Positive i (D.linkedLeft i j θ t)) (hR : Positive i (D.linkedRight i j θ t)) :
    ⟪vector h i (Fin.cons (middleLabel a 0) (leftLabels a)) (prepend i t (D.linkedLeft i j θ t)),
      link h i j D t 1 θ (vector h i (Fin.cons (middleLabel a 1) (rightLabels a))
        (prepend i t (D.linkedRight i j θ t)))⟫_ℂ =
      (eval ν f v a (planeConfigRotation i j hij θ (D.reconstruct i)) : ℂ) := by
  let u : Start 4 i := ⟨k,leftLabels a,_,hL⟩
  let v : Start 4 i := ⟨k,rightLabels a,_,hR⟩
  have hl := Insertion.chain_one h (middleLabel a 0) t u
  have hr' := Insertion.chain_one h (middleLabel a 1) t v
  have hg := D.realLink_time_nonneg i j θ t 1 hgap
  have h₁ := hL.chain ht 1
  have h₂ := hR.chain ht 1
  have h₃ := h₂.shift hg
  have he : D.middleGramCenters i j θ t =
      mirrorPair i (insertionPointCenters i t 1 (D.linkedLeft i j θ t))
        (fun p => insertionPointCenters i t 1 (D.linkedRight i j θ t) p +
          D.realLink i j θ t 1) := by
    simp only [AngularOrderedSplit.middleGramCenters,mirrorPair,reflect_symm,
      AngularOrderedSplit.realLink_one]
  have hs : D.middleGramCenters i j θ t ∈ chart ((1+k)+(1+k)) := he ▸ h₁.pair h₃
  simp only [u,v,Insertion.chain] at hl hr'
  rw [← hl,← hr',link_real h hij,move h _ hg _ h₂,Insertion.inner h _ _ h₁ h₃,middle_labels]
  apply congrArg Complex.ofReal
  have hh := rearrange h hij D a hs
  rw [he] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle
end
