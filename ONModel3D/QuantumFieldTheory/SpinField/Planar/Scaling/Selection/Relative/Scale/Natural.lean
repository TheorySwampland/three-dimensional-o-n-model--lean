module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scale.Tensor
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Restriction of a controlled field can be checked on analytic
germs. Canonical Taylor tensors then commute with both restriction
of the input and restriction of the output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Strip

open Filter
open scoped Topology

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f g : X → Y} {o : X}

theorem tensor_ofFn {n : ℕ} (u : Fin n → X) :
    tensor f o (List.ofFn u) = (n.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ n f o u := by
  have he : (⟨_,(List.ofFn u).get⟩ : Σ m, Fin m → X) = ⟨n,u⟩ :=
    Fin.sigma_eq_of_eq_comp_cast List.length_ofFn (funext fun i => List.get_ofFn u i)
  exact congrArg (fun a : Σ m, Fin m → X =>
    (a.1.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ a.1 f o a.2) he

theorem tensor_congr (h : f =ᶠ[𝓝 o] g) (t : List X) : tensor f o t = tensor g o t := by
  rw [tensor,tensor,(h.iteratedFDeriv ℝ _).eq_of_nhds]

theorem tensor_target [CompleteSpace Y] (h : AnalyticAt ℝ f o) (u : Y →L[ℝ] Z) (t : List X) :
    tensor (u ∘ f) o t = u (tensor f o t) := by
  rw [tensor,tensor,u.iteratedFDeriv_comp_left h.contDiffAt le_rfl,map_smul]
  rfl

theorem tensor_source [CompleteSpace Z] (u : X →L[ℝ] Y) {k : Y → Z}
    (h : AnalyticAt ℝ k (u o)) (t : List X) :
    tensor (k ∘ u) o t = tensor k (u o) (t.map u) := by
  obtain ⟨s,hs,hs',ho⟩ := mem_nhds_iff.mp h.eventually_analyticAt
  have he : AnalyticOnNhd ℝ k s := fun _ hx => hs hx
  have hp := hs'.preimage u.continuous
  have hd := u.iteratedFDerivWithin_comp_right (i := t.length) (x := o)
    (he.contDiffOn hs'.uniqueDiffOn) hs'.uniqueDiffOn hp.uniqueDiffOn ho le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hs' ho,iteratedFDerivWithin_of_isOpen _ hp
    (show o ∈ u ⁻¹' s from ho)] at hd
  conv_rhs => rw [← List.ofFn_get t,List.map_ofFn,tensor_ofFn]
  rw [tensor,hd]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Strip
end
