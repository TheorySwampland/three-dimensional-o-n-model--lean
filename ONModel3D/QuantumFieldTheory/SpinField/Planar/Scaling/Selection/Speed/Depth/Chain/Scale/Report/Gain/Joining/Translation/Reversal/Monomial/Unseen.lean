module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Array

/-! An activated label is already fixed. Given the remaining letters, the event of the whole assignment is the product test on exactly those unfixed positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset
open UniqueCFT.Report (Law splice)
open scoped Classical
variable {A : Type} [Fintype A] {M : Finset Site} {J : Finset ↥M}

def unassigned (M : Finset Site) (J : Finset ↥M) := M \ J.image Subtype.val

def place (M : Finset Site) (J : Finset ↥M) : ↥(unassigned M J) ↪ ↥M where
  toFun i := ⟨i.val,(mem_sdiff.mp i.property).1⟩
  inj' _ _ e := Subtype.ext (congrArg (fun x : ↥M => x.val) e)

theorem place_free (i : ↥(unassigned M J)) : place M J i ∉ J := by
  intro h
  exact (mem_sdiff.mp i.property).2 (mem_image.mpr ⟨place M J i,h,rfl⟩)

theorem place_surjective (i : ↥M) (hi : i ∉ J) :
    ∃ j, place M J j = i := by
  have hh : i.val ∈ unassigned M J := by
    refine mem_sdiff.mpr ⟨i.property,?_⟩
    rintro h
    obtain ⟨y,hy,he⟩ := mem_image.mp h
    exact hi ((Subtype.ext he : y = i) ▸ hy)
  exact ⟨⟨i.val,hh⟩,rfl⟩

omit [Fintype A] in
theorem splice_word (a p y : ↥M → A) :
    splice J a y = p ↔ (∀ i ∈ J, a i = p i) ∧ y ∘ place M J = p ∘ place M J := by
  constructor
  · intro he
    refine ⟨fun i hi => ?_,funext fun i => ?_⟩
    · simpa only [splice,ite_eq_left hi] using congrFun he i
    simpa only [Function.comp_apply,splice,ite_eq_right (place_free i)] using congrFun he (place M J i)
  rintro ⟨hs,hu⟩
  funext i
  by_cases hi : i ∈ J
  · exact (ite_eq_left hi).trans (hs i hi)
  obtain ⟨j,rfl⟩ := place_surjective i hi
  exact (ite_eq_right hi).trans (congrFun hu j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
