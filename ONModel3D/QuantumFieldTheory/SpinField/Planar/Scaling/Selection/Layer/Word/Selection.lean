module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Source

/-! Choose the stationary detector and normalized orbit from ordinary posterior data. -/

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

variable {S U : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {H : FormalMultilinearSeries ℝ V V} {Z : V →L[ℝ] X}
    {ρ κ : ℝ} {G : Potential S U (first H) Z ρ κ}

theorem prediction [FiniteDimensional ℝ X] (R : Transform V (e.prediction m).Test)
    (hg : SplitRight G) (hρ : 0 < ρ) (hH : H 0 = 0)
    (hR : R 0 0 = (e.prediction m).predict)
    (h₁ : ∀ j v, R (j+1) v (e.prediction m).tests.one = 0)
    (hi : ∀ x, (∀ S a, (e.prediction m).average
      (R 1 (fun _ => G.anchor x) ((e.prediction m).tests.word S a)) = 0) → x = 0) :
    ∃ D : Detector A X, Equilibrium (source e m) D G (dual R) R (e.prediction m).average := by
  let p := e.prediction m
  have h := (e.spatial (Reading.Orbit.input m)).layer
  obtain ⟨D,hD,_⟩ := detector p h G.anchor (R := R) (h₁ 0) hi
  refine ⟨D,hg,hρ,hH,?_,dual_apply R,?_,h₁,p.average_one,?_,?_⟩
  · rw [baseline_eq p hR]
    exact source_invariant e m
  · rw [hR]
    change p.predict (p.lift _) = _
    rw [p.predict_lift,p.one]
    rfl
  · rw [baseline_eq p hR]
    exact p.contraction
  rw [baseline_eq p hR,source_law]
  exact hD

/-- Select a detector and its normalized orbit for the actual spatial
prediction. All remaining higher-order data are ordinary test maps. -/
theorem reference [FiniteDimensional ℝ X] [CompleteSpace X] [CompleteSpace V]
    (R : Transform V (e.prediction m).Test)
    (hg : SplitRight G) (hρ : 0 < ρ) (hH : H 0 = 0)
    (hR : R 0 0 = (e.prediction m).predict)
    (h₁ : ∀ j v, R (j+1) v (e.prediction m).tests.one = 0)
    (hi : ∀ x, (∀ S a, (e.prediction m).average
      (R 1 (fun _ => G.anchor x) ((e.prediction m).tests.word S a)) = 0) → x = 0) :
    ∃ D : Detector A X, ∃ P, Equilibrium (source e m) D G (dual R) R (e.prediction m).average ∧
      Kernel.Normalized H (dual R) (source e m).law (e.prediction m).tests.mass
        ((e.prediction m).tests.cylinders.operator D) P := by
  obtain ⟨D,h⟩ := prediction e m R hg hρ hH hR h₁ hi
  obtain ⟨P,hp⟩ := h.normalized
  exact ⟨D,P,h,hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
