module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Far
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! A common neighbourhood of the identity for all points in a
compact source. Both signs permit an enclosing chart to remain fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame

open Critical Filter Set
open QFTInfra.Foundation (Point)
open Real
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ r t a : ℝ} {f g k : Test Q c} {x y : Point 2}
open QFTInfra.CFT (axis)
variable {i : Fin 3} {u : Point 2}
variable {σ R b : ℝ}

theorem margin (σ R : ℝ) (i : Fin 3) (t : ℝ) (x : Point 2) (r : ℝ) :
    gap t (normalized i σ R t (atScale x r)) = r * gap t (normalized i σ R t (atScale x 1)) := by
  simp only [normalized,Function.comp_apply,cell,scale,gap,atScale,Pi.smul_apply,smul_eq_mul]
  ring

theorem local_margin (σ : ℝ) (R : ℝ) (i : Fin 3) (x : Point 2) :
    ContinuousAt (fun z : ℝ × Point 2 => gap z.1 (normalized i σ R z.1 (atScale z.2 1))) (0,x) := by
  simp only [normalized,Function.comp_apply,cell,scale,gap,atScale,Pi.smul_apply,smul_eq_mul,
    Cayley.square]
  fun_prop (disch := simp)

theorem valid (σ : ℝ) (hR : 0 < R) (i : Fin 3) {p : ℝ → Test Q c} (hf : Cayley.Far f)
    (hp : ∀ᶠ t in 𝓝 (0:ℝ), Maps Δ f (p t) (normalized i σ R t)) :
    ∀ᶠ t in 𝓝 (0:ℝ), Cayley.Far (p t) :=
  remains hf (normalized_zero hR i σ) hp (local_margin σ R i) (margin σ R i)

theorem tilted_margin (hR : 0 < R) {p : ℝ → Test Q c} (hf : Cayley.Far f)
    (hp : ∀ᶠ t in 𝓝 (0:ℝ), Maps Δ f (p t) (normalized 0 (-1) R (half t))) :
    ∀ᶠ t in 𝓝 (0:ℝ), Cayley.Far (p t) := by
  refine remains hf (A := fun t => normalized 0 (-1) R (half t))
    (by rw [half_zero]; exact normalized_zero hR 0 (-1)) hp ?_ ?_
  · intro x
    simp only [normalized,Function.comp_apply,cell,scale,gap,atScale,Pi.smul_apply,smul_eq_mul,
      Cayley.square,half]
    fun_prop (disch := norm_num)
  intro t x r
  simp only [normalized,Function.comp_apply,cell,scale,gap,atScale,Pi.smul_apply,smul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end
