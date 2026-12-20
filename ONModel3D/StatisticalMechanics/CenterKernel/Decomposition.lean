module

public import ONModel3D.StatisticalMechanics.CenterKernel.Likelihood

/-! Integrate out the far part of a real free column. The whole inner
region has one common Boltzmann factor, and the likelihood only uses
the endpoints of the cut, center-kernel/latent.md, lines 11–27. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {B D S U V Γ : Finset Site}
    {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)} {T : Finset Site} {I : Finset LatticeBond}

open Prism
open UniqueCFT.Observation.Gaussian (kernel_pos kernel_mul)
local notation "gauss" => UniqueCFT.Observation.Gaussian.kernel

theorem free_signal (hβ : 0 ≤ β) (hd : D ⊆ U) (hi : bridges D U = I)
    (σ : SpinConfiguration N) :
    freeWeight β U σ = freeWeight β D σ * freeWeight β (U \ D) σ *
      Real.exp ⟪signal I (inside D) β σ,signal I (outside D) β σ⟫_ℝ := by
  rw [free_factor hd,hi,signal_inner hβ]

theorem depends_inner (hi : bridges D U = I) (β : ℝ) :
    DependsOn (signal (N := N) I (inside D) β) (D : Set Site) :=
  depends_signal (fun _ he => inside_mem (hi.symm ▸ he)) β

theorem depends_outer (hi : bridges D U = I) (β : ℝ) :
    DependsOn (signal (N := N) I (outside D) β) (↑(U \ D) : Set Site) :=
  depends_signal (fun _ he => outside_mem (hi.symm ▸ he)) β

theorem integral_likelihood (hρ : IsGibbsState 0 ρ) (hβ : 0 ≤ β) (hd : D ⊆ U)
    (hi : bridges D U = I) (ω : SpinConfiguration N)
    (F : SpinConfiguration N → ℝ) (hf : Continuous F) (hF : DependsOn F (D : Set Site)) :
    (∫ σ, F σ ∂(volumeLaw β U 0 ω).toMeasure) =
      ∫ σ, F σ * freeWeight β D σ * likelihood ρ β D U I σ ∂ρ.toMeasure := by
  let X := signal (N := N) I (inside D) β
  let Y := signal (N := N) I (outside D) β
  let J : C(SpinConfiguration N × SpinConfiguration N,ℝ) :=
    ⟨fun z => F z.1 * freeWeight β D z.1 *
      (Real.exp ⟪X z.1,Y z.2⟫_ℝ * freeWeight β (U \ D) z.2),
      ((hf.mul (continuous_freeWeight _ _)).comp continuous_fst).mul
        ((((continuous_signal _ _ _).comp continuous_fst).inner (𝕜 := ℝ)
          ((continuous_signal _ _ _).comp continuous_snd)).rexp.mul
            ((continuous_freeWeight _ _).comp continuous_snd))⟩
  have hx (τ) : DependsOn (fun σ => J (σ,τ)) (D : Set Site) := by
    intro σ ξ he
    simp only [J,X,ContinuousMap.coe_mk,hF he,depends_freeWeight β D he,depends_inner hi β he]
  have hy (σ) : DependsOn (fun τ => J (σ,τ)) (↑(U \ D) : Set Site) := by
    intro τ ξ he
    simp only [J,Y,ContinuousMap.coe_mk,depends_freeWeight β (U \ D) he,depends_outer hi β he]
  have he (σ) : F σ * freeWeight β U σ = J (σ,σ) := by
    simp only [J,ContinuousMap.coe_mk,X,Y,free_signal hβ hd hi]
    ac_rfl
  have h := integral_volume_of_reference hρ β U ω ⟨F,hf⟩
    (hF.mono (Finset.coe_subset.mpr hd))
  simp only [ContinuousMap.coe_mk,he] at h
  have hl : Disjoint D (U \ D) :=
    Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx
  rw [h, integral_split hρ hl J hx hy,← integral_div]
  simp only [J,X,Y,ContinuousMap.coe_mk,integral_const_mul,likelihood,average,mul_div_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
