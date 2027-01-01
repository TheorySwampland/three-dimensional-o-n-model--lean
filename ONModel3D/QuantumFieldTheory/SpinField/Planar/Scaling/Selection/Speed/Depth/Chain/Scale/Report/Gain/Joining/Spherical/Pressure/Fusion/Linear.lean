module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Vanishing
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Among products of centered factors only one-element products
with a nonzero linear term can contribute to the first derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion


open Finset Reference Translation.Vacuum
open scoped Classical Topology

variable {I E W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {P : I → Type} [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℂ (P i)]
    {p : ∀ i, E → P i} {t : Finset I}

theorem flat (f : ContinuousMultilinearMap ℂ (fun j : t => P j.val) W)
    (hp : ∀ i ∈ t, HasFDerivAt (𝕜 := ℂ) (p i) 0 0) :
    HasFDerivAt (𝕜 := ℂ) (fun x => f (fun j => p j.val x)) 0 (0 : E) := by
  let q (x : E) := fun j : t => p j.val x
  have he : HasFDerivAt (𝕜 := ℂ) q 0 0 := by
    apply hasFDerivAt_pi''
    intro i
    rw [ContinuousLinearMap.comp_zero]
    exact hp _ i.property
  have hd := (f.hasFDerivAt (q 0)).comp 0 he
  rw [ContinuousLinearMap.comp_zero] at hd
  exact hd

theorem nonsingle (f : ContinuousMultilinearMap ℂ (fun j : t => P j.val) W)
    (hp : ∀ i ∈ t, AnalyticAt ℂ (p i) 0) (h₀ : ∀ i ∈ t, p i 0 = 0)
    {hit : I → Prop} (hl : ∀ i ∈ t, ¬ hit i → HasFDerivAt (𝕜 := ℂ) (p i) 0 0)
    (ht : ¬ ∃ i, t = {i} ∧ hit i) :
    HasFDerivAt (𝕜 := ℂ) (fun x => f (fun j => p j.val x)) 0 (0 : E) := by
  rcases lt_or_ge 1 t.card with hm|hm
  · exact multiple f hm hp h₀
  refine flat f fun i hi => hl i hi fun hh => ht ⟨i,?_,hh⟩
  exact eq_singleton_iff_unique_mem.mpr
    ⟨hi,fun j hj => card_le_one_iff.mp hm hj hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
