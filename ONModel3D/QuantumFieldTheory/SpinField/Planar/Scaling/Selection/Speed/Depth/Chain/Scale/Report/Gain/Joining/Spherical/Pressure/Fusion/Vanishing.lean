module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Decode
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! A multilinear product containing two vanishing factors has
zero differential at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion


open Finset Reference Translation.Vacuum
open scoped Classical Topology

variable {I E W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {P : I → Type} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℂ (P i)]
    {p : ∀ i, E → P i} {t : Finset I}

theorem multiple (f : ContinuousMultilinearMap ℂ (fun j : t => P j.val) W)
    (ht : 1 < t.card) (hp : ∀ i ∈ t, AnalyticAt ℂ (p i) 0)
    (h₀ : ∀ i ∈ t, p i 0 = 0) :
    HasFDerivAt (𝕜 := ℂ) (fun x => f (fun j => p j.val x)) 0 (0 : E) := by
  let q (x : E) := fun j : t => p j.val x
  have hq : AnalyticAt ℂ q 0 :=
    AnalyticAt.pi (f := fun j : t => p j.val) fun j => hp _ j.property
  have he : f.linearDeriv (q 0) = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    rw [ContinuousMultilinearMap.linearDeriv_apply]
    refine sum_eq_zero fun j _ => ?_
    obtain ⟨i,hi,hne⟩ := exists_mem_ne ht j.val
    have hd : (⟨i,hi⟩ : t) ≠ j := fun eq => hne (congrArg Subtype.val eq)
    apply f.map_coord_zero ⟨i,hi⟩
    rw [Function.update_of_ne hd]
    exact h₀ i hi
  have hd := (f.hasFDerivAt (q 0)).comp 0 hq.differentiableAt.hasFDerivAt
  rw [he,ContinuousLinearMap.zero_comp] at hd
  exact hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
