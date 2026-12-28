module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Dilation
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.FieldUnique
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Compact
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Law

/-! Recover the dilation of the full law, including the cell
volume factor, from its conformal identity on compact probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart

open MeasureTheory Stress Recovery.Smooth.Exterior Critical Critical.Interaction
open QFTInfra.Foundation

variable {μ : FieldLaw 2} {Δ : ℝ}

theorem compact_dilation (hc : ConformalLaw μ Δ) (r : Spacing) :
    μ.toMeasure.map (Ball.read Set.univ ∘ (fun ω => ω.comp (Dilation.pull r))) =
      μ.toMeasure.map (Ball.read Set.univ ∘ (fun ω => r.val ^ (Δ-3) • ω)) := by
  let f (g : Ball.Compact Set.univ) := Dilation.pull r g.val
  let u (g : Ball.Compact Set.univ) := r.val ^ (Δ-3) • g.val
  have he : (Ball.read Set.univ ∘ (fun ω => r.val ^ (Δ-3) • ω)) = Ball.values u := by
    ext ω g
    change r.val ^ (Δ-3) • ω g.val = ω (r.val ^ (Δ-3) • g.val)
    rw [map_smul]
  rw [he]
  refine Ball.same_record (f := f) (g := u) ?_
  intro n d
  have hf (j : Fin n) : HasCompactSupport ⇑(f (d j)) :=
    (d j).property.1.comp_homeomorph (Dilation.space r).toHomeomorph
  obtain ⟨g,hg,ht⟩ := (hc n (f ∘ d) hf).1 1 0 r.val (by simp) r.property
  have hu : g = u ∘ d := by
    funext j
    apply SchwartzMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (Dilation.space r).surjective x
    have h := ht j y
    rw [Matrix.one_mulVec,add_zero] at h
    exact h
  exact hu ▸ hg

theorem scales (hc : ConformalLaw μ Δ) : Scales μ Δ := by
  intro r
  let D := fun ω : Field 2 => ω.comp (Dilation.pull r)
  let U := fun ω : Field 2 => r.val ^ (Δ-3) • ω
  have hd : Measurable D := ((Dilation.pull r).precomp ℝ).continuous.measurable
  have hu : Measurable U := (continuous_const_smul _).measurable
  change μ.map D = μ.map U
  apply OrderedPhase.fieldLaw_ext_of_map_eval
  intro f
  have hf : Measurable[information Set.univ] (fun ω : Field 2 => ω f) :=
    evaluate fun _ hx => (hx trivial).elim
  obtain ⟨v,hv,he⟩ := Ball.factor hf
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (continuous_eval_const f).measurable hd,
    Measure.map_map (continuous_eval_const f).measurable hu,he,
    Function.comp_assoc,Function.comp_assoc,
    ← Measure.map_map hv ((Ball.read_measurable _).comp hd),
    ← Measure.map_map hv ((Ball.read_measurable _).comp hu)]
  exact congrArg (Measure.map v) (compact_dilation hc r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart
