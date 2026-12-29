module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Space.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Translation
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.FieldUnique
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Compact
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Law

/-! The two signed permutation groups preserve the magnetic law
in any chosen unit, including the scale at the initial visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Omit

open Reference MeasureTheory Stress Critical NonGaussian Recovery.Smooth.Exterior
open Recovery.Letter Recovery.Letter.Restart.Symmetry
open QFTInfra.Foundation
open Stress.Fixed.Construction.Mesh.Root (embed)
open UniqueCFT.Report (Law)
open scoped Topology

variable {μ : FieldLaw 2} {Δ : ℝ}

def spatial (u : Space) : SpinTest 2 →L[ℝ] SpinTest 2 :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (point_linear u).symm.toContinuousLinearEquiv

def rotate (u : Space) (ω : Field 2) : Field 2 := ω.comp (spatial u)

theorem measurable_rotate (u : Space) : Measurable (rotate u) :=
  ((spatial u).precomp ℝ).continuous.measurable

theorem rotation_record (hc : ConformalLaw μ Δ) (u : Space) :
    μ.toMeasure.map (Ball.read Set.univ) =
      μ.toMeasure.map (Ball.read Set.univ ∘ rotate u) := by
  let f (g : Ball.Compact Set.univ) := g.val
  let T (g : Ball.Compact Set.univ) := spatial u g.val
  refine Ball.same_record (f := f) (g := T) ?_
  intro n d
  obtain ⟨g,hg,he⟩ := (hc n (f ∘ d) (fun j => (d j).property.1)).1
    (matrix u) 0 1 (matrix_orthogonal u) one_pos
  have h : g = T ∘ d := by
    funext j
    apply SchwartzMap.ext
    intro x
    have ht := he j ((point_linear u).symm x)
    rw [matrix_point,← point_linear_apply,LinearIsometryEquiv.apply_symm_apply,one_smul,
      add_zero,Real.one_rpow,one_smul] at ht
    exact ht
  exact h ▸ hg

theorem rotation_preserving (hc : ConformalLaw μ Δ) (u : Space) :
    MeasurePreserving (rotate u) μ.toMeasure μ.toMeasure := by
  refine ⟨measurable_rotate u,?_⟩
  suffices h : μ.map (rotate u) = μ from congrArg ProbabilityMeasure.toMeasure h
  apply OrderedPhase.fieldLaw_ext_of_map_eval
  intro f
  have hf : Measurable[information Set.univ] (fun ω : Field 2 => ω f) :=
    evaluate fun _ hx => (hx trivial).elim
  obtain ⟨v,hv,he⟩ := Ball.factor hf
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_map (continuous_eval_const f).measurable (measurable_rotate _),he,
    Function.comp_assoc,← Measure.map_map hv ((Ball.read_measurable _).comp (measurable_rotate u)),
    ← Measure.map_map hv (Ball.read_measurable _),rotation_record hc u]

def internal (s : Recovery.Letter.Restart.Symmetry.Spin) : SpinTest 2 →L[ℝ] SpinTest 2 :=
  SchwartzMap.postcompCLM (spin s).toContinuousLinearEquiv.toContinuousLinearMap

def transform (g : Group3) (ω : Field 2) : Field 2 := (rotate g.1 ω).comp (internal g.2)

theorem transform_preserving (hc : ConformalLaw μ Δ) (ho : Critical.Interaction.OrthogonalLaw μ)
    (g : Group3) (a : ℝ) : MeasurePreserving (transform g)
      (μ.map fun ω => a • ω).toMeasure (μ.map fun ω => a • ω).toMeasure := by
  have hi : MeasurePreserving (fun ω : Field 2 => ω.comp (internal g.2)) μ.toMeasure μ.toMeasure :=
    ⟨((internal g.2).precomp ℝ).continuous.measurable,
      congrArg ProbabilityMeasure.toMeasure (ho (spin g.2))⟩
  have ht : MeasurePreserving (transform g) μ.toMeasure μ.toMeasure :=
    hi.comp (rotation_preserving hc g.1)
  have hm : Measurable (fun ω : Field 2 => a • ω) := (continuous_const_smul a).measurable
  have he : transform g ∘ (fun ω => a • ω) = (fun ω => a • ω) ∘ transform g := rfl
  refine ⟨ht.measurable,?_⟩
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_map ht.measurable hm,he,
    ← Measure.map_map hm ht.measurable,ht.map_eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Omit
end
