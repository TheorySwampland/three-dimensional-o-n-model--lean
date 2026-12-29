module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Condition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Region

/-! The redraw of a head register given its label and rim is a product
of a function of the head and a function of the label, rim and exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open MeasureTheory UniqueCFT.Entropy
open Scaling.Equator
open Scaling.Equator.Loop.Time.Light.Wave (rest restrictBits)
open Scaling.Equator.Contact.Outer
open Entry (observe)
open Plane (Bit)
open Plane.Bridge (Config)
open Recovery.Block.Variation (cell)

local notation "Pat" => UniqueCFT.Entropy.Pattern

variable {S T D : Finset Bit}

/-- The digits of a head, its rim and the remaining exterior. -/
def frame (hS : S ⊆ D) (hT : T ⊆ S) : Pat D ≃ (Pat T × Pat (S \ T)) × Pat (D \ S) :=
  (Mutual.subsetSplit hS).trans ((Mutual.subsetSplit hT).prodCongr (Equiv.refl _))

theorem frame_weight (ν : ProbabilityMeasure Config) (hS : S ⊆ D) (hT : T ⊆ S) (w : Pat D) :
    ν.toMeasure.real (cell (fun σ => (observe T σ,observe (S \ T) σ)) (frame hS hT w).1 ∩
      cell (observe (D \ S)) (frame hS hT w).2) = UniqueCFT.Entropy.weight (Plane.data ν) w := by
  rw [UniqueCFT.Entropy.weight, Plane.data, ProbabilityMeasure.toMeasure_map, measureReal_def,
    measureReal_def, Measure.map_apply Plane.measurable_word (measurableSet_cylinder w)]
  congr 2
  ext σ
  have h : frame hS hT (observe D σ) = ((observe T σ,observe (S \ T) σ),observe (D \ S) σ) := rfl
  change (_ = _ ∧ _ = _) ↔ observe D σ = w
  rw [← (frame hS hT).injective.eq_iff, h]
  exact ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

theorem product_table {I : Type} [DecidableEq I] (ν : ProbabilityMeasure Config)
    (hS : S ⊆ D) (hT : T ⊆ S) (f : Pat T × Pat (S \ T) → I) :
    ∃ r c : Pat D → ℝ, (∀ w, 0 ≤ r w) ∧ (∀ w, 0 ≤ c w) ∧
      (∀ w v, restrictBits hS w = restrictBits hS v → r w = r v) ∧
      (∀ w v, f (frame hS hT w).1 = f (frame hS hT v).1 → rest T w = rest T v → c w = c v) ∧
      (∑ w, |UniqueCFT.Entropy.weight (Plane.data ν) w - r w * c w|) =
        Entry.left ν.toMeasure (fun σ => (observe T σ,observe (S \ T) σ)) (observe (D \ S))
          (Label.tag f) := by
  let e := frame hS hT
  let q : Config → Pat T × Pat (S \ T) := fun σ => (observe T σ,observe (S \ T) σ)
  let p (x : (Pat T × Pat (S \ T)) × Pat (D \ S)) :=
    ν.toMeasure.real (cell q x.1 ∩ cell (observe (D \ S)) x.2)
  let m (u : Pat T × Pat (S \ T)) := ν.toMeasure.real (cell q u)
  have hm (u) : 0 ≤ m u := measureReal_nonneg
  refine ⟨fun w => m (e w).1 / Redraw.mass (Label.tag f) m (Label.tag f (e w).1),
    fun w => Redraw.mass (Label.tag f) (fun u => p (u,(e w).2)) (Label.tag f (e w).1),
    fun w => div_nonneg (hm _) (Redraw.mass_nonneg _ hm _),
    fun w => Redraw.mass_nonneg _ (fun _ => measureReal_nonneg) _, ?_, ?_, ?_⟩
  · intro w v h
    have he : (e w).1 = (e v).1 := congrArg (Mutual.subsetSplit hT) h
    simp only [he]
  · intro w v hf h
    have h₁ : (e w).1.2 = (e v).1.2 :=
      congrArg (restrictBits (Finset.sdiff_subset_sdiff hS (Finset.Subset.refl T))) h
    have h₂ : (e w).2 = (e v).2 :=
      congrArg (restrictBits (Finset.sdiff_subset_sdiff_right D hT)) h
    have ht : Label.tag f (e w).1 = Label.tag f (e v).1 := Prod.ext hf h₁
    simp only [ht,h₂]
  · unfold Entry.left
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← frame_weight ν hS hT w]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
