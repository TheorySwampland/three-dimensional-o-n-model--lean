module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Definition
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Minimum height and relative coordinates

For each possible location of the minimum, first split off its
coordinate, then add it to all the other coordinates. This triangular
map preserves Lebesgue measure on the full space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Minimum

open MeasureTheory
open scoped ENNReal

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Rest (i : I) := {j : I // j ≠ i} → ℝ

def split (i : I) : (I → ℝ) ≃ᵐ ℝ × Rest i :=
  (Homeomorph.piSplitAt i (fun _ => ℝ)).toMeasurableEquiv

def fill (i : I) (p : ℝ × Rest i) : I → ℝ :=
  (split i).symm (p.1,fun j => p.2 j + p.1)

theorem fill_at (i : I) (p : ℝ × Rest i) : fill i p i = p.1 := by
  simp [fill,split]

theorem fill_other (i : I) (p : ℝ × Rest i) {j : I} (h : j ≠ i) :
    fill i p j = p.2 ⟨j,h⟩ + p.1 := by
  simp [fill,split,h]

theorem split_preserving (i : I) :
    MeasurePreserving (split i) volume (volume.prod volume) := by
  have hp := measurePreserving_piEquivPiSubtypeProd (fun _ : I => (volume : Measure ℝ))
    (fun j => j = i)
  let _ : Fintype {j : I // j = i} := Subtype.fintype (fun j => j = i)
  have hq := measurePreserving_piUnique (fun _ : {j : I // j = i} => (volume : Measure ℝ))
  exact (hq.prod (MeasurePreserving.id _)).comp hp

theorem fill_preserving (i : I) :
    MeasurePreserving (fill i) (volume.prod volume) volume := by
  have h : MeasurePreserving (fun p : ℝ × Rest i => (p.1,fun j => p.2 j + p.1))
      (volume.prod volume) (volume.prod volume) := by
    refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun u (d : Rest i) j => d j + u) ?_ ?_
    · exact Measurable.of_eval fun _ =>
        ((measurable_pi_apply _).comp measurable_snd).add measurable_fst
    · exact Filter.Eventually.of_forall fun u =>
        (measurePreserving_add_right (volume : Measure (Rest i)) (fun _ => u)).map_eq
  exact ((split_preserving i).symm _).comp h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Minimum
end
