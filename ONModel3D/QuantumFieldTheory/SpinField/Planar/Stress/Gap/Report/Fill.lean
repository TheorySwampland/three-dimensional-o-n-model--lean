module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Erase
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-!
# Reading annular observations from their full-spin records

Reduction to the exact free volume is valid for all bounded Borel
functions, since continuous tests already determine the pattern law.
The arbitrary filling of an off-sphere record does not enter an
identity on the original probability space.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open Critical NonGaussian MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace

variable {A s m : ℕ} {π : ProbabilityMeasure (Pattern 2 (annulus A s))}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {noise : ProbabilityMeasure ℝ}
    {a : Fin m → Site → SpinSpace 2} {C D : ℝ}

open StatisticalMechanics
open scoped Classical

theorem annulus_law (hπ : IsAnnulusLaw A s π) :
    π.toMeasure = (patternLaw betaChi (annulus A s) 0).toMeasure := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  rw [integral_patternLaw]
  exact hπ F.toContinuousMap

theorem annulus_integral (hπ : IsAnnulusLaw A s π) {X : Observable} (hm : Measurable X) :
    (∫ σ, X σ ∂(freeLaw (annulus A s)).toMeasure) =
      ∫ η, X (fillRegion (annulus A s) (exterior 0) η) ∂π.toMeasure := by
  rw [integral_freeLaw _ hm, annulus_law hπ, integral_patternLaw]

def spinOf (v : SpinSpace 2) : Spin 2 :=
  ⟨if v ∈ Metric.sphere (0 : SpinSpace 2) 1 then v else (exterior (N := 2) 0 0).val, by
    split
    · assumption
    · exact (exterior (N := 2) 0 0).property⟩

theorem spinOf_measurable : Measurable spinOf := by
  have hm : Measurable (fun v : SpinSpace 2 => if v ∈ Metric.sphere (0 : SpinSpace 2) 1
      then v else (exterior (N := 2) 0 0).val) :=
    Measurable.ite Metric.isClosed_sphere.measurableSet measurable_id measurable_const
  exact hm.subtype_mk

theorem spinOf_val (v : Spin 2) : spinOf v.val = v := Subtype.ext (ite_eq_left v.property)

def inflate (v : Values s) : SpinConfiguration 2 := fun x =>
  if hx : x ∈ shell s then spinOf (v ⟨x, hx⟩) else exterior 0 x

theorem inflate_measurable (s : ℕ) : Measurable (inflate (s := s)) := by
  refine Measurable.of_eval fun x => ?_
  by_cases hx : x ∈ shell s
  · simp only [inflate, dite_eq_left hx]
    exact spinOf_measurable.comp (measurable_pi_apply _)
  · simp only [inflate, dite_eq_right hx]
    exact measurable_const

theorem inflate_read {r : ℕ} (hr : shell r ⊆ annulus A s) {X : Observable}
    (hx : DependsOn X (shell r : Set Site)) (σ : Pattern 2 (annulus A s)) :
    X (inflate (read r σ)) = X (fillRegion (annulus A s) (exterior 0) σ) := by
  refine hx fun x hx' => ?_
  have h : x ∈ shell r := hx'
  simp only [inflate, read, fillRegion, spinAt, dite_eq_left h, dite_eq_left (hr h), spinOf_val]

theorem near_shell (hA : 1 ≤ A) (s : ℕ) : shell s ⊆ annulus A s :=
  Finset.sdiff_subset_sdiff (Cut.box_subset (Nat.mul_le_mul_right s (by omega)))
    (Cut.box_subset (by omega))

theorem far_shell (hA : 1 ≤ A) (s : ℕ) : shell (A * s) ⊆ annulus A s := by
  have h := Nat.le_mul_of_pos_left s hA
  exact Finset.sdiff_subset_sdiff (Cut.box_subset (by rw [mul_assoc 4]; omega))
    (Cut.box_subset (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
