module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Field

/-! Restricting a spin field to the physical annulus is equivalent
to keeping all real one-colour windows there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation

open MeasureTheory Critical Filter QFTInfra.Foundation
open NonGaussian (betaChi)
open Uniqueness (Realizes)
open scoped Topology

abbrev Annulus (t : ℝ) :=
  {g : SpinTest 2 // ∀ x, g x ≠ 0 → t / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * t}

abbrev Scalar (t : ℝ) :=
  {g : RealTest // ∀ x, g x ≠ 0 → t / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * t}

namespace Annulus

variable {t : ℝ}

def read (t : ℝ) (ω : Field 2) (g : Annulus t) := ω g.val

def all (t : ℝ) : Window t (Fin 2 × Scalar t) where
  colour := Prod.fst
  test a := a.2.val
  inside a := a.2.property

def project (g : Annulus t) (i : Fin 2) : Scalar t :=
  ⟨projectTest (N := 2) i g.val, fun x hx => g.property x fun h => hx (by
    change (g.val x) i = 0
    rw [h]
    rfl)⟩

def assemble (z : Fin 2 × Scalar t → ℝ) (g : Annulus t) :=
  ∑ i, z (i,project g i)

theorem assemble_measurable : Measurable (assemble (t := t)) :=
  Measurable.of_eval fun g => Finset.measurable_sum _ fun i _ => measurable_pi_apply (i,project g i)

theorem assemble_read (t : ℝ) : assemble ∘ (all t).observe = read t := by
  funext ω g
  change (∑ i : Fin (2 : ℕ+), ω (componentTest i (projectTest (N := 2) i g.val))) = ω g.val
  rw [← map_sum,sum_component_project]

def component (a : Fin 2 × Scalar t) : Annulus t :=
  ⟨componentTest (N := 2) a.1 a.2.val, fun x hx => a.2.property x fun he => hx (by
    change a.2.val x • EuclideanSpace.single a.1 (1 : ℝ) = 0
    rw [he,zero_smul])⟩

def split (y : Annulus t → ℝ) (a : Fin 2 × Scalar t) := y (component a)

theorem split_measurable : Measurable (split (t := t)) :=
  Measurable.of_eval fun a => measurable_pi_apply (component a)

theorem read_measurable (t : ℝ) : Measurable (read t) :=
  Measurable.of_eval fun _ => (continuous_eval_const _).measurable

private theorem pull {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : Field 2 → α} {g : α → β} {P Q : FieldLaw 2}
    (hf : Measurable f) (hg : Measurable g)
    (h : (P.toMeasure.map (g ∘ f)).MutuallySingular (Q.toMeasure.map (g ∘ f))) :
    (P.toMeasure.map f).MutuallySingular (Q.toMeasure.map f) := by
  rw [← Measure.map_map hg hf, ← Measure.map_map hg hf] at h
  refine ⟨g ⁻¹' h.nullSet,hg h.measurableSet_nullSet,?_,?_⟩
  · rw [← Measure.map_apply hg h.measurableSet_nullSet]
    exact h.measure_nullSet
  · rw [← Set.preimage_compl, ← Measure.map_apply hg h.measurableSet_nullSet.compl]
    exact h.measure_compl_nullSet

theorem singular_iff (P Q : FieldLaw 2) :
    (P.toMeasure.map (read t)).MutuallySingular (Q.toMeasure.map (read t)) ↔
    (P.toMeasure.map (all t).observe).MutuallySingular (Q.toMeasure.map (all t).observe) := by
  constructor
  · intro h
    rw [← assemble_read] at h
    exact pull (all t).measurable assemble_measurable h
  · intro h
    exact pull (read_measurable t) split_measurable h

variable {ι : Type*} {l : Filter ι} {u : ℕ → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {S : LatticeFamily} {p : RealTest} {Q M : FieldLaw 2} {j : ι → ℕ} {f : ι → Pair}

/-- Test the source on one magnetic field at a time. The limiting field
may be singular outside the annulus, where it is never read. -/
theorem separated (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (ht : 0 < t) (hj : Tendsto j l atTop)
    (hs : (Q.toMeasure.map (read t)).MutuallySingular (M.toMeasure.map (read t)))
    (hc : ∀ g : Annulus t, Tendsto
      (fun i => ∫ σ, (f i).source σ • Window.exponential g.val (Window.normalized h (j i) σ)
        ∂vacuum) l (𝓝 (∫ ω, Window.exponential g.val ω ∂M.toMeasure))) :
    ∃ I : Type, Nonempty (Phase l t (u ∘ j) f I) :=
  ⟨_,⟨(all t).of_field h hν hS hp ht hj M ((singular_iff Q M).mp hs)
    (fun g hg => hc ⟨g,hg⟩)⟩⟩

end Annulus
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation
