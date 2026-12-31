module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Reading
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! The derivative of the normalized initial activity is the
normalized graph column. The microscopic weight can therefore
be evaluated on the very same letter reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu

open Filter
open scoped Topology

variable {U V E ι : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι}

variable {A : Type} {m r : ℕ} {Q : E →L[ℝ] U}
    (y : Reading A m r V E) (W : U →L[ℝ] V)

def adapt (W : U →L[ℝ] V) (f : ℝ → V → E) (t : ℝ) (x : U) := f t (W x)

theorem Reading.derivative (h : ∀ x, Q (y.graph (W x)) = x)
    {f : ℝ → V → E} {D : ℝ × V →L[ℝ] E}
    (hf : HasStrictFDerivAt (Function.uncurry f) D 0)
    (he : ∀ x, D (0,x) = y.graph x) :
    let g := Function.uncurry (adapt W f)
    HasStrictFDerivAt g (fderiv ℝ g 0) 0 ∧ ∀ x, fderiv ℝ g 0 (0,x) = (y.normalized W h).J x := by
  let M := (ContinuousLinearMap.id ℝ ℝ).prodMap W
  have ht : HasStrictFDerivAt (Function.uncurry (adapt W f)) (D.comp M) 0 :=
    hf.comp_continuousLinearMap_of_eq M (map_zero _)
  dsimp only
  rw [ht.hasFDerivAt.fderiv]
  exact ⟨ht,fun x => he (W x)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
