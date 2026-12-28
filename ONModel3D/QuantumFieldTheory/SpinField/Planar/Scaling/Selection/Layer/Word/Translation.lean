module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Generator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Column

/-! Transport real finite word symbols along the motion of the detected orbit. -/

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

variable [Fintype A] {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Cylinders A E}
    {t : Base σ V E} {r : σ → FormalMultilinearSeries ℝ X (Sequence (V × E))}
    {m : E →L[ℝ] ℝ} {D : Detector A X} {n : σ → ℕ}

open Reference.Substitution

variable {P : ℤ → FormalMultilinearSeries ℝ X (V × E)}

def test (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : Cylinders A E) (x : Letter.Pattern A) : V × E →L[ℝ] ℝ :=
  (B.entry x.1 x.2).comp (ContinuousLinearMap.snd ℝ V E)

theorem Limits.symbol [l.NeBot] (h : Limits l b (B.words t r) p)
    (hr : Orbit.Motion l (reading V (B.operator D)) r P)
    (j : ℤ) (x : Letter.Pattern A) :
    p j x = C (constantCoeff (p j x)) +
      scalar b ((test V B x).compFormalMultilinearSeries (P j)) := by
  refine h.identify ?_ ?_
  · ext v
    simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply',hr.centered,
      _root_.zero_apply,map_zero]
  intro k hk v
  refine (test_limit hr (test V B x) j k v).congr fun s => ?_
  simp only [Cylinders.words,signal,ContinuousLinearMap.compFormalMultilinearSeries_apply',
    FormalMultilinearSeries.add_apply,constFormalMultilinearSeries_apply_of_ne_zero hk.ne',
    zero_add,layer_apply]
  rfl

/-- The exact word shift uses the same measured step for every support
and every degree, once the real stationary law has fixed the constants. -/
theorem Limits.translate [l.NeBot] (h : Limits l b (B.words t r) p)
    (hr : Orbit.Motion l (reading V (B.operator D)) r P)
    (hc : ∀ j x, constantCoeff (p j x) = constantCoeff (p 0 x))
    (j : ℤ) (x : Letter.Pattern A) :
    p (j+1) x = subst (Letter.step (generator b (reading V (B.operator D)) P)) (p j x) := by
  rw [step,h.symbol hr (j+1),h.symbol hr j,hc (j+1),hc j]
  exact limit_step hr _ _ _

theorem Limits.carries [l.NeBot] {c : ℕ} {K : Channel c A}
    (h : Limits l b (B.words t r) p)
    (hr : Orbit.Motion l (reading V (B.operator D)) r P)
    (hc : ∀ x, constantCoeff (p 1 x) = constantCoeff (p 0 x))
    (hk : p 1 = Letter.update K _ (p 0)) :
    Letter.Carries K (p 0) (generator b (reading V (B.operator D)) P) := by
  intro x
  rw [← hk,step,h.symbol hr 1,h.symbol hr 0,hc]
  exact limit_step hr (test V B x) 0 _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
