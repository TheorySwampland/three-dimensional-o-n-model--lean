module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall

/-! Substitute local observables only against exterior tests in the original free state. The identity is stable under translation and disjoint products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {P Q : Set Site} {X Y U V Z : Observable}
    {K M L N : ℝ}

structure Exchange (ν : ProbabilityMeasure Ω) (P : Set Site) (X Y : Observable) : Prop where
  left : IsBoundedObservable X
  right : IsBoundedObservable Y
  source : DependsOn X P
  image : DependsOn Y P
  equal : ∀ Z : Observable, IsBoundedObservable Z → DependsOn Z Pᶜ →
    (∫ σ, X σ * Z σ ∂ν.toMeasure) = ∫ σ, Y σ * Z σ ∂ν.toMeasure

namespace Exchange

theorem refl (hX : IsBoundedObservable X) (hl : DependsOn X P) : Exchange ν P X X :=
  ⟨hX,hX,hl,hl,fun _ _ _ => rfl⟩

theorem symm (h : Exchange ν P X Y) : Exchange ν P Y X :=
  ⟨h.right,h.left,h.image,h.source,fun Z hZ hz => (h.equal Z hZ hz).symm⟩

theorem trans (h : Exchange ν P X Y) (k : Exchange ν P Y Z) : Exchange ν P X Z :=
  ⟨h.left,k.right,h.source,k.image,fun W hW hw => (h.equal W hW hw).trans (k.equal W hW hw)⟩

theorem mono (h : Exchange ν P X Y) (hs : P ⊆ Q) : Exchange ν Q X Y :=
  ⟨h.left,h.right,h.source.mono hs,h.image.mono hs,fun Z hZ hz =>
    h.equal Z hZ (hz.mono (Set.compl_subset_compl.mpr hs))⟩

theorem translated (h : Exchange ν P X Y) (hν : IsFreeBoundaryState betaChi ν) (u : Site) :
    Exchange ν ((u + ·) '' P) (X ∘ StatisticalMechanics.shift u) (Y ∘ StatisticalMechanics.shift u) := by
  refine ⟨h.left.translate _,h.right.translate _,
    fun _ _ e => h.source fun x hx => e _ ⟨x,hx,rfl⟩,
    fun _ _ e => h.image fun x hx => e _ ⟨x,hx,rfl⟩,fun Z hZ hz => ?_⟩
  let W := Z ∘ StatisticalMechanics.shift (-u)
  have hw : IsBoundedObservable W := hZ.translate _
  have hl : DependsOn W Pᶜ := by
    intro σ τ e
    apply hz
    intro x hx
    exact e _ (fun hh => hx ⟨-u+x,hh,add_neg_cancel_left u x⟩)
  exact (Construction.integral_translate_mul hν u h.left hZ).trans
    ((h.equal W hw hl).trans (Construction.integral_translate_mul hν u h.right hZ).symm)

theorem mul (h : Exchange ν P X Y) (k : Exchange ν Q U V) (hd : Disjoint P Q) :
    Exchange ν (P ∪ Q) (X * U) (Y * V) := by
  refine ⟨h.left.mul k.left,h.right.mul k.right,
    fun _ _ e => congrArg₂ (· * ·) (h.source.mono Set.subset_union_left e)
      (k.source.mono Set.subset_union_right e),
    fun _ _ e => congrArg₂ (· * ·) (h.image.mono Set.subset_union_left e)
      (k.image.mono Set.subset_union_right e),fun Z hZ hz => ?_⟩
  have h₁ : DependsOn (U*Z) Pᶜ := fun _ _ e => congrArg₂ (· * ·)
    (k.source.mono (show Q ⊆ Pᶜ from fun _ hq hp => Set.disjoint_left.mp hd hp hq) e)
    (hz.mono (Set.compl_subset_compl.mpr Set.subset_union_left) e)
  have h₂ : DependsOn (Y*Z) Qᶜ := fun _ _ e => congrArg₂ (· * ·)
    (h.image.mono (show P ⊆ Qᶜ from fun _ hp hq => Set.disjoint_left.mp hd hp hq) e)
    (hz.mono (Set.compl_subset_compl.mpr Set.subset_union_right) e)
  have h₃ := h.equal (U*Z) (k.left.mul hZ) h₁
  have h₄ := k.equal (Y*Z) (h.right.mul hZ) h₂
  simp only [Pi.mul_apply] at h₃ h₄
  simp only [Pi.mul_apply,mul_assoc]
  simp only [mul_left_comm (U _) (Y _),mul_left_comm (V _) (Y _)] at h₄
  exact h₃.trans h₄

end Exchange

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
