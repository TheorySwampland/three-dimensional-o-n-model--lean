module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Weak
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.FieldUnique
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Compact
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Law

/-! Translation of the entire magnetic law follows from the
similarity identity on finite compact tests. Consequently the
initial and all restarted letter laws are homogeneous. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart

open Reference MeasureTheory Stress Recovery.Smooth.Exterior QFTInfra.Foundation

variable {μ : FieldLaw 2} {Δ : ℝ}

def shift (i : Site) (ω : Field 2) : Field 2 := ω.comp (Reference.translate i)

theorem measurable_shift (i : Site) : Measurable (shift i) :=
  ((Reference.translate i).precomp ℝ).continuous.measurable

theorem compact_shift (hc : ConformalLaw μ Δ) (i : Site) :
    μ.toMeasure.map (Ball.read Set.univ) =
      μ.toMeasure.map (Ball.read Set.univ ∘ shift i) := by
  let f (g : Ball.Compact Set.univ) := g.val
  let u (g : Ball.Compact Set.univ) := Reference.translate i g.val
  refine Ball.same_record (f := f) (g := u) ?_
  intro n d
  let b : Point 2 := fun j => (i j:ℝ)
  obtain ⟨g,hg,he⟩ := (hc n (f ∘ d) (fun j => (d j).property.1)).1 1 b 1
    (by simp) one_pos
  have h : g = u ∘ d := by
    funext j
    apply SchwartzMap.ext
    intro x
    have ht := he j (x-b)
    simp only [Matrix.one_mulVec,one_smul,sub_add_cancel,Real.one_rpow] at ht
    exact ht
  exact h ▸ hg

theorem preserving (hc : ConformalLaw μ Δ) (i : Site) :
    MeasurePreserving (shift i) μ.toMeasure μ.toMeasure := by
  refine ⟨measurable_shift i,?_⟩
  suffices h : μ.map (shift i) = μ from congrArg ProbabilityMeasure.toMeasure h
  apply OrderedPhase.fieldLaw_ext_of_map_eval
  intro f
  have hf : Measurable[information Set.univ] (fun ω : Field 2 => ω f) :=
    evaluate fun _ hx => (hx trivial).elim
  obtain ⟨v,hv,he⟩ := Ball.factor hf
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_map (continuous_eval_const f).measurable (measurable_shift _),he,
    Function.comp_assoc,← Measure.map_map hv ((Ball.read_measurable _).comp (measurable_shift i)),
    ← Measure.map_map hv (Ball.read_measurable _),compact_shift hc i]

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem homogeneous (hc : ConformalLaw μ Δ) (U : Reader A) : Homogeneous (U.sensor.draw μ) := by
  refine U.sensor.homogeneous μ shift (preserving hc) ?_
  intro i ω j
  simp only [Reader.sensor,translate_add]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart
