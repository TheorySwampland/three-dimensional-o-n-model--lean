module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Projection

/-! The actual signed law supplies the linear coefficient reading of every marked test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word

open Filter Asymptotics Module Reference Meet MvPowerSeries
open UniqueCFT.Rigidity.Approx (taylor coeff_taylor letter counts)
open scoped Classical Topology

variable {A X ι : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {σ : Type*} {l : Filter σ} {b : Basis ι ℝ X}
    {u : ℤ → Reference.Expansion σ A X}
    {p : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ}


open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Reading.Tests A E}
    {t : Base σ V (E →L[ℝ] ℝ)}
    {r : σ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}
    {D : Detector A X} {n : σ → ℕ}
    {P : ℤ → FormalMultilinearSeries ℝ X (V × (E →L[ℝ] ℝ))}
    {q : Letters A} {c : ℕ} {K : Channel c A}
    {a : σ → ℝ} {y : σ → X} {τ : σ → Finset Site}

open Reference.Action (Series)
open Reference.Substitution (scalar)

def probe (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (x : E) :
    V × (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ x).comp (ContinuousLinearMap.snd ℝ V (E →L[ℝ] ℝ))

/-- The ordinary dual coefficients of the signed law on the limiting
orbit, including the stationary background. -/
def law (b : Basis ι ℝ X) (u : E →L[ℝ] ℝ)
    (P : ℤ → FormalMultilinearSeries ℝ X (V × (E →L[ℝ] ℝ))) (i : ℤ)
    (d : ι →₀ ℕ) : E →L[ℝ] ℝ :=
  (if d = 0 then u else 0) +
    ∑ w : Fin d.degree → ι with counts w = d,
      (P i d.degree (b.equivFunL.symm.toContinuousLinearMap ∘ letter w)).2

theorem law_test (b : Basis ι ℝ X) (u : E →L[ℝ] ℝ)
    (P : ℤ → FormalMultilinearSeries ℝ X (V × (E →L[ℝ] ℝ))) (i : ℤ) (x : E) :
    Action.evaluate (law b u P i) (Series.embed x) =
      C (u x) + scalar b ((probe V x).compFormalMultilinearSeries (P i)) := by
  ext d
  rw [Action.evaluate_embed,map_add,coeff_C,scalar,coeff_taylor _ (d := d) rfl,
    law,_root_.add_apply,_root_.sum_apply]
  split <;> rfl

omit [Nonempty A] in
theorem marked (b : Basis ι ℝ X) (Q : Reading.Sample B q)
    (P : ℤ → FormalMultilinearSeries ℝ X (V × (E →L[ℝ] ℝ)))
    {m : Action.Mask A E} (hm : ∀ S x, m.mark S x B.one = B.word S x)
    (S : Finset Site) (x : ↥S → A) :
    Action.evaluate (law b Q.law P 0) ((m.events ι).mark S x (Series.embed B.one)) =
      C (entries q S x) + scalar b
        ((test V B.cylinders ⟨S,x⟩).compFormalMultilinearSeries (P 0)) := by
  rw [m.embed,hm,law_test,Q.law_word]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
