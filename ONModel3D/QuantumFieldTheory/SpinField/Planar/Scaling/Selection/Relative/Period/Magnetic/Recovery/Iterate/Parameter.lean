module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Iterate.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Iterate.Operator

/-! Pull the real iteration back along any analytic table
representative. The seed need only lie in the base-point domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Iterate

open Filter Report
open scoped Topology

variable {Z E X : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set E} {L : E →L[ℝ] ℝ} {ε : ℝ} {b : E} {o : X}
    {G : X → E → E} {a : X → E} {x : Z → X}

def along (G : X → E → E) (x : Z → X) (p : Z × E) := G (x p.1) p.2

theorem parameter (h : Contract (G o) s L ε)
    (hf : ∀ v, AnalyticAt ℝ (fun p : X × E => G p.1 p.2) (o,v))
    (ha : AnalyticAt ℝ a o) (he : ∀ᶠ y in 𝓝 o, G y (a y) = a y)
    (hb : b ∈ s) (hy : a o ∈ s)
    (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = o) :
    Orbit (along G x) (run (along G x) b) (a ∘ x) := by
  subst o
  refine trajectory h (fun y => ?_) (ha.comp hx) ?_ hb hy
  · exact (hf y).comp_of_eq ((hx.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl
  exact (hx.continuousAt.eventually he).mono fun z hz => hz.symm

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem run_parameter (G : X → E → E) (x : Z → X) (b : E) (k : ℕ) (z : Z) :
    run (along G x) b k z = (G (x z))^[k] b := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Iterate
end
