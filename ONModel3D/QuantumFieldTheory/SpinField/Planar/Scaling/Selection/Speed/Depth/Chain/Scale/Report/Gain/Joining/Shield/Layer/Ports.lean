module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Box

/-! For an initial record with identical visible and retained
prefixes, swapping the inner side preserves the shorter record.
Keeping the exterior fixed preserves the longer record as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Raw (Evidence Draw)
open Raw.Exchange (patch)
open scoped Classical

variable {I : Type} {A : I → Type} {Λ : Finset Site} {R : Finset I} {U V : Finset Site}
    {Y Z B : Type} {f : (∀ i, A i) → Y} {a : (∀ i, A i) → B} {g : Y → Z}
    {P : Ports (∀ i, A i)} {x y : ∀ i, A i}

structure Cut (P : Ports (∀ i, A i)) (U V : Finset Site) (R : Finset I) : Prop where
  inner : ∀ x y, ∀ j ∈ U, P.all j (patch R x y) y
  outer : ∀ x y, ∀ j ∉ V, P.all j (patch R x y) x
  kept : ∀ x y, (∀ j ∈ V \ U, P.visible j x y) → ∀ j ∈ V \ U, P.kept j (patch R x y) y

theorem Cut.swap (h : Cut P U V R) (ht : P.Test U V f a g)
    (he : g (f x) = g (f y)) :
    f (patch R x y) = f x ∧ g (f (patch R y x)) = g (f y) ∧ a (patch R x y) = a y := by
  have hg := ht.short _ _ (h.inner x y) (h.kept x y (ht.visible _ _ he))
  have hg' := ht.short _ _ (h.inner y x) (h.kept y x (ht.visible _ _ he.symm))
  exact ⟨ht.long _ _ (hg.trans he.symm) (h.outer x y),hg'.trans he,ht.center _ _ (h.inner x y)⟩

structure Unchanged (P : Ports (∀ i, A i)) (U V : Finset Site)
    (R : Finset I) (H : Evidence (∀ i, A i)) (Λ : Finset Site) : Prop where
  inner : ∀ x y, ∀ j ∈ U, P.all j (patch R x y) x
  outer : ∀ x y, ∀ j ∉ V, P.all j (patch R x y) x
  kept : ∀ x y : Draw Λ (∀ i, A i), H.same x y →
    ∀ j ∈ V \ U, P.kept j (patch R x.2 y.2) x.2

theorem Unchanged.access {S : Finset Site} {H : Evidence (∀ i, A i)}
    (h : Unchanged P U V R H Λ) (ht : P.Test U V f a g) :
    Raw.Exchange.Access (Λ := Λ) (Evidence.record f) H S R where
  pins _ _ he := (notMem_empty _ he).elim
  code x y he := ht.long _ _ (ht.short _ _ (h.inner _ _) (h.kept x y he)) (h.outer _ _)

theorem extends_record (f : (∀ i, A i) → Y) (g : Y → Z) :
    (Evidence.record (g ∘ f)).Adds (Evidence.record f) :=
  ⟨Subset.refl _,fun _ _ he => congrArg g he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
