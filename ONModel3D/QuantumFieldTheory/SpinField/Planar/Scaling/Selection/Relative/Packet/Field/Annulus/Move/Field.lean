module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Pair.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor.Step
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.FieldUnique
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Compact
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Law

/-! # Moving a magnetic field by a real vector

A similarity of ratio one preserves the compact record. Factor each
single evaluation through that record to obtain invariance on the full
field. Dilation multiplies the translation vector by the cell width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open Reference MeasureTheory Stress QFTInfra.Foundation
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Smooth.Exterior

variable {μ : FieldLaw 2} {Δ : ℝ}

def move (x : Point 2) (ω : Field 2) : Field 2 := ω.comp (SchwartzMap.compSubConstCLM ℝ x)

theorem measurable_move (x : Point 2) : Measurable (move x) :=
  ((SchwartzMap.compSubConstCLM ℝ x).precomp ℝ).continuous.measurable

theorem move_zero (ω : Field 2) : move 0 ω = ω := by
  apply ContinuousLinearMap.ext
  intro f
  apply congrArg ω
  exact SchwartzMap.ext fun y => by simp

theorem move_add (x y : Point 2) (ω : Field 2) : move x (move y ω) = move (x+y) ω := by
  apply ContinuousLinearMap.ext
  intro f
  apply congrArg ω
  apply SchwartzMap.ext
  intro z
  change f (z-y-x) = f (z-(x+y))
  rw [← sub_add_eq_sub_sub,add_comm y x]

def moveEquiv (x : Point 2) : Field 2 ≃ᵐ Field 2 :=
  ⟨⟨move x,move (-x),fun ω => by rw [move_add,neg_add_cancel,move_zero],
      fun ω => by rw [move_add,add_neg_cancel,move_zero]⟩,
    measurable_move x,measurable_move (-x)⟩

theorem D_move (Δ : ℝ) (m : ℕ) (x : Point 2) (ω : Field 2) :
    Sensor.D Δ m (move x ω) = move ((width m:ℝ) • x) (Sensor.D Δ m ω) := by
  apply ContinuousLinearMap.ext
  intro f
  suffices h : SchwartzMap.compSubConstCLM ℝ x (Dilation.pull (Recovery.Letter.Restart.wide m) f) =
      Dilation.pull (Recovery.Letter.Restart.wide m)
        (SchwartzMap.compSubConstCLM ℝ ((width m:ℝ) • x) f) from
    congrArg (fun g => ((width m:ℝ)^3 / (width m:ℝ)^Δ) • ω g) h
  apply SchwartzMap.ext
  intro y
  change f ((width m:ℝ) • (y-x)) = f ((width m:ℝ) • y - (width m:ℝ) • x)
  rw [smul_sub]

private theorem compact_move (hc : ConformalLaw μ Δ) (x : Point 2) :
    μ.toMeasure.map (Ball.read Set.univ) = μ.toMeasure.map (Ball.read Set.univ ∘ move x) := by
  let f (g : Ball.Compact Set.univ) := g.val
  let u (g : Ball.Compact Set.univ) := SchwartzMap.compSubConstCLM ℝ x g.val
  refine Ball.same_record (f := f) (g := u) ?_
  intro n d
  obtain ⟨g,hg,he⟩ := (hc n (f ∘ d) (fun j => (d j).property.1)).1 1 x 1
    (by simp) one_pos
  have h : g = u ∘ d := by
    funext j
    apply SchwartzMap.ext
    intro y
    have ht := he j (y-x)
    simp only [Matrix.one_mulVec,one_smul,sub_add_cancel,Real.one_rpow] at ht
    exact ht
  exact h ▸ hg

theorem move_preserving (hc : ConformalLaw μ Δ) (x : Point 2) :
    MeasurePreserving (move x) μ.toMeasure μ.toMeasure := by
  refine ⟨measurable_move x,?_⟩
  suffices h : μ.map (move x) = μ from congrArg ProbabilityMeasure.toMeasure h
  apply OrderedPhase.fieldLaw_ext_of_map_eval
  intro f
  have hf : Measurable[information Set.univ] (fun ω : Field 2 => ω f) :=
    evaluate fun _ hx => (hx trivial).elim
  obtain ⟨v,hv,he⟩ := Ball.factor hf
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_map (continuous_eval_const f).measurable (measurable_move _),he,
    Function.comp_assoc,← Measure.map_map hv ((Ball.read_measurable _).comp (measurable_move x)),
    ← Measure.map_map hv (Ball.read_measurable _),compact_move hc x]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
