module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Observation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import Mathlib.Tactic.Tauto

/-! The remote label and the remaining columns together read the full
complement of a single enlarged patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp

open Filter MeasureTheory UniqueCFT.Entropy
open Entry (observe head rest Head)
open Recovery.Block.Variation (cell)
open Plane (block layer)
open Plane.Bridge (Config)

theorem left_reindex {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq I]
    (μ : Measure Config) (r : Config → X) {g : Config → Y} {h : Config → Z} (a : X → I)
    (e : Y ≃ Z) (he : ∀ x, e (g x) = h x) :
    Entry.left μ r h a = Entry.left μ r g a := by
  have hc (y : Y) : cell h (e y) = cell g y := by
    ext x
    simp only [cell,Set.mem_ofPred_eq,← he x,e.injective.eq_iff]
  simp only [Entry.left,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← e.sum_comp]
  simp only [Redraw.redrawLeft,hc]

variable {A B P Q : Finset Sweep.Site} {I : Type} [DecidableEq I]

theorem left_exterior (μ : Measure Config) (hb : B ⊆ Q) (hd : Disjoint P Q)
    {n : ℕ} (hq : Q ⊆ layer n) (m : ℕ) (a : Head A P m → I) :
    Entry.left μ (head A P m) (rest B P Q n m) (Label.tag a) =
      Entry.left μ (head A P m) (observe (block m (layer n) \ block m P)) (Label.tag a) := by
  let S := block m P
  let T := block m Q
  let D := block m (layer n)
  have h₁ : Disjoint T (D \ (S ∪ T)) :=
    (show Disjoint (S ∪ T) (D \ (S ∪ T)) from disjoint_sdiff_self_right).mono_left Finset.subset_union_right
  have h₂ : T ∪ (D \ (S ∪ T)) = D \ S := by
    ext i
    have h₃ : i ∈ T → i ∈ D := fun hi => Plane.block_mono le_rfl hq hi
    have h₄ : i ∈ T → i ∉ S := fun hi =>
      Finset.disjoint_left.mp (Plane.block_disjoint m hd).symm hi
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  let e := (split h₁ h₂).trans
    ((Mutual.subsetSplit (Plane.block_mono (k := m) le_rfl hb)).prodCongr (Equiv.refl _))
  exact left_reindex μ _ _ e (fun _ => rfl)

theorem ramp_exterior {ν : ProbabilityMeasure Config} (hb : B ⊆ Q) (hd : Disjoint P Q)
    {a : Config → I} {d : ℝ} (ht : Entry.ramp ν A B P Q a d)
    {f : ∀ m, Head A P m → I} (hf : Entry.Face ν.toMeasure A P a f) :
    ∀ᶠ n in atTop, ∀ᶠ m in atTop,
      Entry.left ν.toMeasure (head A P m) (observe (block m (layer n) \ block m P))
        (Label.tag (f m)) ≤ d := by
  filter_upwards [ht f hf,Plane.Limit.eventually_layer Q] with n hn hQ
  filter_upwards [hn] with m hm
  rwa [← left_exterior _ hb hd hQ _ _]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp
end
