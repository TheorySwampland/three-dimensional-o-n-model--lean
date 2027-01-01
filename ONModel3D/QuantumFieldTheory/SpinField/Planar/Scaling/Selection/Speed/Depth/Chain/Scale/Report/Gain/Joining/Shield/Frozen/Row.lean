module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Read

/-! A physical reading depends on a finite family of supports and is a bounded measurable test in each of those slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen

open Finset Network Network.Flow Acceleration
open Support (Space Fiber)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ}
    {X Z : Finset Site} {D V T : Finset (Finset Site)}

abbrev Row (F : Frame κ) (u r : ℝ) := ∀ X, Space F u r X

def line (q : ℝ) (x : Bundle.Activity F u r) : Row F u r :=
  fun X => Bundle.view F u r (q^2) X x

def points (η : Wide) (w : ∀ X, Fiber F u r X) : Row F u r :=
  fun X => Support.point η (w X)

structure Test (D : Finset (Finset Site)) (f : Row F u r → ℝ) : Prop where
  agree : ∀ x y, (∀ X ∈ D, x X = y X) → f x = f y
  tested : ∀ x X, X ∈ D → Tested (fun M => f (update x X M))

def Realized (D : Finset (Finset Site)) (f : Row F u r → ℝ) : Prop :=
  ∃ (e : Fin D.card ≃ ↥D)
    (A : ContinuousMultilinearMap ℝ (fun i => Space F u r (e i).val) ℝ),
    (∀ v i, Tested (fun M => A (update v i M))) ∧
      ∀ x, f x = A (fun i => x (e i).val)

variable {f k : Row F u r → ℝ}

theorem Realized.test (h : Realized D f) : Test D f := by
  obtain ⟨e,A,ht,he⟩ := h
  refine ⟨fun x y hh => ?_,fun x X hX => ?_⟩
  · rw [he,he]
    exact congrArg A (funext fun i => hh _ (e i).property)
  obtain ⟨i,hi⟩ := e.surjective ⟨X,hX⟩
  have hi' : (e i).val = X := congrArg Subtype.val hi
  subst X
  have hv (M : Space F u r (e i).val) :
      (fun j => update x (e i).val M (e j).val) =
        update (fun j => x (e j).val) i M := by
    funext j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self,Function.update_self]
    have hn : (e j).val ≠ (e i).val := fun h => hj (e.injective (Subtype.ext h))
    rw [Function.update_of_ne hn,Function.update_of_ne hj]
  simp only [he,hv]
  exact ht _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen
end
