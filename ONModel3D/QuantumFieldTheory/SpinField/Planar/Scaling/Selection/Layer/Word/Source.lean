module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Combine

/-! Realize the stationary channel law on the prediction tests and inherit its measured contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word

open Reference Meet Meet.Reading Meet.Posterior Meet.Coupling Meet.Resolvent
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E V Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {B : Reading.Tests A E} {q : Letters A} {Q : Reading.Sample B q}

variable [Nonempty A] {c : ℕ} {K : Channel c A} {hk : K.push q = q}
    (e : Reading.Orbit.Estimates hk) (m : ℕ)

/-- A stationary realization on the same test space on which the
centered prediction contracts. The observation uses time zero. -/
def source : Reading.Sample (e.prediction m).tests q where
  embed := (e.spatial m).embed.comp (e.prediction m).read
  one := by
    let p := e.prediction m
    change (e.spatial m).embed (p.read (p.lift (e.spatial (Reading.Orbit.input m)).tests.one)) = _
    rw [p.read_lift]
    exact (congrArg (e.spatial m).embed
      ((e.spatial (Reading.Orbit.input m)).view_one (e.spatial m))).trans (e.spatial m).sample.one
  word S x := by
    let p := e.prediction m
    change (e.spatial m).embed
      (p.read (p.lift ((e.spatial (Reading.Orbit.input m)).tests.word S x))) = _
    rw [p.read_lift]
    exact (congrArg (e.spatial m).embed
      ((e.spatial (Reading.Orbit.input m)).view_word (e.spatial m) S x)).trans
        ((e.spatial m).sample.word S x)
  positive := (e.spatial m).sample.positive

theorem source_law : (source e m).law = (e.prediction m).average := by
  let p := e.prediction m
  let h := e.spatial (Reading.Orbit.input m)
  let k := e.spatial m
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨f,rfl⟩ := p.surjective x
  change (Reading.Orbit.source hk).law (k.embed (p.read (p.lift f))) =
    (Reading.Orbit.source hk).law (h.embed f)
  rw [p.read_lift]
  exact congrArg (Reading.Orbit.source hk).law (h.forget k f)

theorem source_invariant : (e.prediction m).posterior (source e m).law = (source e m).law := by
  rw [source_law]
  exact (e.prediction m).invariant

theorem source_contraction :
    ‖(e.prediction m).posterior.comp (remove (e.prediction m).tests.mass (source e m).law)‖ < 1 := by
  rw [source_law]
  exact e.contraction m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
