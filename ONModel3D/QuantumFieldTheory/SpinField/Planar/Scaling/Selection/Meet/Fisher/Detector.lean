module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Visibility

/-! An actual finite detector for stationary square-integrable
insertions. Visibility is reduced to independence of the insertions
modulo constants in the original letter law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher

open Reading Reading.Orbit Reference Coupling
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q} (e : Estimates hk) (m : ℕ)

def sample : Sample (e.prediction m).tests q where
  embed := (e.spatial m).embed.comp (e.prediction m).read
  positive := Reverse.positive hk
  one := by
    let P := e.prediction m
    change (e.spatial m).embed (P.read (P.lift (e.spatial (input m)).tests.one)) = _
    rw [P.read_lift]
    exact ((e.spatial (input m)).forget (e.spatial m) _).trans ((e.spatial (input m)).one)
  word S x := by
    let P := e.prediction m
    change (e.spatial m).embed (P.read (P.lift ((e.spatial (input m)).tests.word S x))) = _
    rw [P.read_lift]
    exact ((e.spatial (input m)).forget (e.spatial m) _).trans
      ((e.spatial (input m)).word S x)

theorem embed_lift (f : (e.spatial (input m)).Space) :
    (sample e m).embed ((e.prediction m).lift f) = (e.spatial (input m)).embed f := by
  change (e.spatial m).embed ((e.prediction m).read ((e.prediction m).lift f)) = _
  rw [Prediction.read_lift]
  exact (e.spatial (input m)).forget (e.spatial m) _

theorem predict (f : (e.prediction m).Test) :
    (sample e m).embed ((e.prediction m).predict f) = step hk ((sample e m).embed f) := by
  obtain ⟨g,rfl⟩ := (e.prediction m).surjective f
  rw [Prediction.predict_lift,embed_lift,embed_lift]
  exact (e.spatial (input m)).iterate_embed g

variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {C : ℝ}

theorem detector (hm : Mixing.Bound q C) (L : V →L[ℝ] Hilbert q) (I : X →L[ℝ] V)
    (h : ∀ x (t : ℝ), L (I x) = t • (Hilbert.tests q).one → x = 0) :
    let P := e.prediction m
    let G := (read (sample e m) hk).comp L
    ∃ D : Detector A X, Separates I G (P.posterior.comp (remove P.tests.mass P.average))
      (P.tests.cylinders.operator D) ∧
      ∀ x (d : P.Test →L[ℝ] ℝ), d P.tests.one = 0 → d = G (I x) + P.posterior d →
        D.eval (P.tests.cylinders.table d) = x := by
  intro P G
  exact P.detector (I := I) (G := G) (e.spatial (input m)).layer
    (fun x => read_one (sample e m) hk (L x)) (injective (sample e m) hk hm L I h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher
