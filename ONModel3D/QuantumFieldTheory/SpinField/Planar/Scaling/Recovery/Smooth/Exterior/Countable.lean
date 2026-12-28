module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Record
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Constructions.Cylinders

/-!
# Countably many windows for each measurable reading

Restrict each rational level set to countably many coordinates of
the product. Completing the remaining coordinates by zero gives a
measurable function on a countable product of real lines.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior

open Critical MeasureTheory QFTInfra.Foundation

private theorem countable_projection {I : Type*} {f : (I → ℝ) → ℝ} (hf : Measurable f) :
    ∃ J : Set I, J.Countable ∧ ∃ g : (J → ℝ) → ℝ, Measurable g ∧
      f = g ∘ J.domRestrict := by
  classical
  choose S U hS hu using fun t : ℚ =>
    (hf (measurableSet_Ioi : MeasurableSet (Set.Ioi (t:ℝ)))).eq_preimage_restrict_countable
  let J := ⋃ t, S t
  let fill (u : J → ℝ) (i : I) := if h : i ∈ J then u ⟨i,h⟩ else 0
  have hm : Measurable fill := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i ∈ J
    · simp only [fill,dite_eq_left hi]
      exact measurable_pi_apply _
    simp only [fill,dite_eq_right hi]
    exact measurable_const
  refine ⟨J,Set.countable_iUnion hS,f ∘ fill,hf.comp hm,?_⟩
  funext x
  refine eq_of_forall_rat_lt_iff_lt fun t => ?_
  have he : (S t).domRestrict (fill (J.domRestrict x)) = (S t).domRestrict x := by
    funext i
    have hi : i.val ∈ J := Set.mem_iUnion.mpr ⟨t,i.property⟩
    change fill (J.domRestrict x) i.val = x i.val
    simp only [fill,dite_eq_left hi]
    rfl
  change x ∈ f ⁻¹' Set.Ioi (t:ℝ) ↔ fill (J.domRestrict x) ∈ f ⁻¹' Set.Ioi (t:ℝ)
  rw [hu t,Set.mem_preimage,Set.mem_preimage,he]

theorem countable_record {U : Set (Point 2)} {X : Field 2 → ℝ}
    (hX : Measurable[information U] X) :
    ∃ I : Set (Window U), I.Countable ∧ ∃ g : (I → ℝ) → ℝ, Measurable g ∧
      X = g ∘ (I.domRestrict ∘ record U) := by
  obtain ⟨f,hf,rfl⟩ := hX.exists_eq_measurable_comp
  obtain ⟨I,hI,g,hg,rfl⟩ := countable_projection hf
  exact ⟨I,hI,g,hg,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior
end
