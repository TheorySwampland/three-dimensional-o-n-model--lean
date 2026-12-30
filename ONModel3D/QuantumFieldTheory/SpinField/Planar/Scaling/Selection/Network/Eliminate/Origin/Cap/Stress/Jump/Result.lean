module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Jump.Field
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Cutoff

/-! The negative-time trace minus the positive-time trace of the normal
stress is the sum of the weighted time derivatives of the marks on the plane. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction (Kernel)
open Stress.WardFlux Stress.WardFlux.Single
open scoped Topology ContDiff

theorem plane_jump {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {n : ℕ}
    (hw : LocalLaw G K Δ) (hg : Fields G) (l : Fin n → Fin 2) {y : Config 2 n}
    (hy : Function.Injective y) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {c : Fin n → ℝ} (he : ∀ i, (y i 0 = 0 ∧ f =ᶠ[𝓝 ⟨y i 1,y i 2⟩] fun _ => c i) ∨
      (y i 0 ≠ 0 ∧ c i = 0)) :
    Tendsto (fun s => ∫ z : ℂ, f z * (entry G l y 0 0 ![-s,z.re,z.im] -
      entry G l y 0 0 ![s,z.re,z.im])) (𝓝[>] 0)
      (𝓝 (∑ i, c i * fderiv ℝ (K n l) y (Pi.single i (axis 0)))) := by
  obtain ⟨g,hs,hb,heq,ht⟩ := Jump.test_cylinder hf hc he
  have ho (i) (hi : y i 0 ≠ 0) : c i = 0 := ((he i).resolve_left (fun h => hi h.1)).2
  have H := Jump.field_flux hg l hy hs hb heq ho hc ht
  rw [hw l hy contDiff_const (Killing.constant _) hs hb heq] at H
  simpa [localAction,jac] using H

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
