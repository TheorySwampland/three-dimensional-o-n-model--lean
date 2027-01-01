module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Evolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Curve
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! An invariant real subspace contains both spin components of the
imaginary rotation. This follows by solving the same linear equation
in the subspace and using uniqueness in the ambient space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set ℝ} {x y : E} {a t C : ℝ} {d : ℂ}
    {L D : ℝ → E →L[ℝ] ℂ}
variable [FiniteDimensional ℝ E] {W : Submodule ℝ E} {A : E →ₗ[ℝ] E}
    {F G : ℝ → E}

open Ward.Spin (evolution evolution_zero evolution_deriv block)

private theorem invariant {B : E →L[ℝ] E} (hw : ∀ x ∈ W, B x ∈ W)
    (hf : ∀ t, HasDerivAt F (B (F t)) t) (h₀ : F 0 ∈ W) (t : ℝ) : F t ∈ W := by
  let _ : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let J := B.restrict hw
  let v : W := ⟨F 0,h₀⟩
  let g (t : ℝ) : E := (evolution J v t).val
  have hg (t : ℝ) : HasDerivAt g (B (g t)) t :=
    W.subtypeL.hasFDerivAt.comp_hasDerivAt t (evolution_deriv J v t)
  have he : F = g :=
    ODE_solution_unique_univ (v := fun _ => B) (s := fun _ => univ)
      (fun _ => B.lipschitzWith.lipschitzOnWith) (fun t => ⟨hf t,mem_univ _⟩)
      (fun t => ⟨hg t,mem_univ _⟩)
      (show F 0 = g 0 by rw [show g 0 = (evolution J v 0).val from rfl,evolution_zero])
  rw [he]
  exact (evolution J v t).property

theorem components (hw : ∀ x ∈ W, A x ∈ W) (h₀ : F 0 ∈ W) (hg : G 0 = 0)
    (hd : ∀ t, HasDerivAt F (-A (G t)) t ∧ HasDerivAt G (A (F t)) t)
    (t : ℝ) : F t ∈ W ∧ G t ∈ W := by
  let B := block A.toContinuousLinearMap
  have hb (v : E × E) (hv : v ∈ W.prod W) : B v ∈ W.prod W :=
    ⟨W.neg_mem (hw v.2 hv.2),hw v.1 hv.1⟩
  have he (t : ℝ) : HasDerivAt (fun s => (F s,G s)) (B (F t,G t)) t :=
    (hd t).1.prodMk (hd t).2
  exact invariant hb he ⟨h₀,hg.symm ▸ W.zero_mem⟩ t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity
end
