module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reflection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Sum
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample
import ONModel3D.StatisticalMechanics.Cylinder

/-! A lattice reading depends on finitely many strictly positive-time
spins, even when two windows overlap. Time reversal intertwines the
sampling of a test with sampling of its reflected test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror.Lattice

open Critical Filter MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint latticeTimeReflection)

variable {S : LatticeFamily} (hS : IsRawField S) (z : UnitFn) (a : Spacing)

private theorem point_reflect (x : Site) :
    point 0 (latticePoint a.val (latticeTimeReflection x)) = latticePoint a.val x := by
  funext i
  rw [point_apply]
  by_cases hi : i = 0 <;> simp [latticePoint, latticeTimeReflection, hi]

include hS in
theorem sample_reflect (σ : SpinConfiguration 2) (f : RealTest) :
    magnetic ((z a).val • S a σ) (reflect 0 f) =
      magnetic ((z a).val • S a (σ ∘ latticeTimeReflection)) f := by
  have h := latticeTimeReflection.hasSum_iff.mpr (hasSum_magnetic hS z a σ (reflect 0 f))
  apply h.unique
  apply (hasSum_magnetic hS z a (σ ∘ latticeTimeReflection) f).congr_fun
  intro x
  simp only [Function.comp_apply, reflect_apply, point_reflect]

include hS in
private theorem reads_sample {f : RealTest} (hf : Above 0 f) :
    ∀ᶠ r in atTop, ReadsPositiveTime r
      (fun σ => magnetic ((z a).val • S a σ) f) := by
  obtain ⟨R,hR⟩ := OrderedPhase.exists_sample_box (inverseMesh a) f hf.1.1
  filter_upwards [StatisticalMechanics.eventually_subset_box (box R)] with r hr σ τ he
  apply (hasSum_magnetic hS z a σ f).unique
  apply (hasSum_magnetic hS z a τ f).congr_fun
  intro x
  by_cases hx : f (latticePoint a.val x) = 0
  · simp [hx]
  have hmem : x ∈ box R := by
    by_contra hh
    apply hx
    have h := hR x hh
    rw [samplePoint_inverseMesh] at h
    exact h
  have ht : 0 < a.val * (x 0 : ℝ) := hf.2 _ hx
  have hp : 0 < x 0 := by exact_mod_cast pos_of_mul_pos_right ht a.property.le
  rw [he x (hr hmem) hp]

/-- Polynomial in the sampled complex spin and its conjugate. -/
def read (S : LatticeFamily) (z : UnitFn) (a : Spacing) (W : Word)
    (σ : SpinConfiguration 2) : ℂ :=
  (W.1.map (magnetic ((z a).val • S a σ))).prod *
    starRingEnd ℂ (W.2.map (magnetic ((z a).val • S a σ))).prod

include hS in
theorem continuous_read (W : Word) : Continuous (read S z a W) :=
  (Collision.continuous_word W.1 W.2).comp ((lattice_scaled hS z).continuous a)

include hS in
theorem reads_word {W : Word} (hW : Supported 0 W) :
    ∀ᶠ r in atTop, ReadsPositiveTime r (read S z a W) := by
  have h (L : List RealTest) (hl : ∀ f ∈ L, Above 0 f) :
      ∀ᶠ r in atTop, ∀ f ∈ L, ReadsPositiveTime r
        (fun σ => magnetic ((z a).val • S a σ) f) :=
    (eventually_all_finite L.finite_toSet).mpr fun f hf => reads_sample hS z a (hl f hf)
  filter_upwards [h _ hW.1, h _ hW.2] with r hr hs σ τ he
  have h₁ : W.1.map (magnetic ((z a).val • S a σ)) =
      W.1.map (magnetic ((z a).val • S a τ)) :=
    List.map_congr_left fun f hf => hr f hf σ τ he
  have h₂ : W.2.map (magnetic ((z a).val • S a σ)) =
      W.2.map (magnetic ((z a).val • S a τ)) :=
    List.map_congr_left fun f hf => hs f hf σ τ he
  rw [read, read, h₁, h₂]

/-- The pullback of the reflected magnetic word conjugates each factor. -/
def kernel (ν : State) (P Q : SpinConfiguration 2 → ℂ) : ℝ :=
  (∫ σ, starRingEnd ℂ (P (σ ∘ latticeTimeReflection)) * Q σ ∂ν.toMeasure).re

include hS in
theorem form_eq (ν : State) (W V : Word) :
    form (law ν S z a) 0 W V = kernel ν (read S z a W) (read S z a V) := by
  rw [form, moment, law, ProbabilityMeasure.toMeasure_map, integral_map
    ((lattice_scaled hS z) a).1.aemeasurable
    (Collision.continuous_word _ _).aestronglyMeasurable]
  apply congrArg Complex.re
  apply integral_congr_ae
  filter_upwards with σ
  simp only [read, List.map_append, List.prod_append, List.map_map, Function.comp_def,
    sample_reflect hS z a, map_mul, starRingEnd_self_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror.Lattice
end
