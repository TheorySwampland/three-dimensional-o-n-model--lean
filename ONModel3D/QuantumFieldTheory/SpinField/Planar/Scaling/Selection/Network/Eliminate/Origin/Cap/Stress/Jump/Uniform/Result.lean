module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Jump.Uniform.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Jump.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Cutoff

/-! The plane jump is uniform over compact families of separated magnetic
configurations at fixed times. This permits smearing the spatial positions. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction (Kernel)
open Stress.WardFlux Stress.WardFlux.Single
open scoped Topology ContDiff

theorem plane_jump_uniform {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {n : ℕ}
    (hw : LocalLaw G K Δ) (hg : Fields G) (l : Fin n → Fin 2) {Y : Set (Config 2 n)}
    (hY : IsCompact Y) (hy : ∀ y ∈ Y, Function.Injective y)
    (ht : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ i, y i 0 = y' i 0)
    {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {c : Fin n → ℝ} (he : ∀ y ∈ Y, ∀ i, (y i 0 = 0 ∧ f =ᶠ[𝓝 ⟨y i 1,y i 2⟩] fun _ => c i) ∨
      (y i 0 ≠ 0 ∧ c i = 0)) :
    TendstoUniformlyOn (fun s y => ∫ z : ℂ, f z * (entry G l y 0 0 ![-s,z.re,z.im] -
      entry G l y 0 0 ![s,z.re,z.im]))
      (fun y => ∑ i, c i * fderiv ℝ (K n l) y (Pi.single i (axis 0))) (𝓝[>] 0) Y := by
  rcases Y.eq_empty_or_nonempty with rfl | h₀
  · exact tendstoUniformlyOn_empty
  obtain ⟨g,hs,hb,heq,hf₀⟩ := Jump.test_cylinder_on h₀ ht hf hc he
  obtain ⟨R,hR,hsmall⟩ := Jump.cylinder_radius hb
  have h := Jump.uniform_exhaust hg l hY hy hs hb heq hsmall
  refine (h.congr_right ?_).congr ?_
  · intro y h
    refine (Jump.density_charge G l g y).symm.trans ?_
    rw [hw l (hy y h) contDiff_const (Killing.constant _) hs hb (heq y h)]
    simp [localAction,jac]
  have hf₁ : ∀ᶠ t in 𝓝 0, ∀ z : ℂ, g ![-t,z.re,z.im] = f z :=
    (show Tendsto Neg.neg (𝓝 (0 : ℝ)) (𝓝 0) by simpa using continuous_neg.tendsto (0 : ℝ)).eventually hf₀
  filter_upwards [Ioo_mem_nhdsGT hR,hf₀.filter_mono nhdsWithin_le_nhds,
    hf₁.filter_mono nhdsWithin_le_nhds] with s hs' h₁ h₂
  intro y h
  have ho (i) (hi : y i 0 ≠ 0) : c i = 0 := ((he y h i).resolve_left (fun h => hi h.1)).2
  exact Jump.field_trace hg l (hy y h) hs hb (heq y h) ho hc hR hsmall hs'.1 hs'.2 h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
