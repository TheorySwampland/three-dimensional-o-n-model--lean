module

public import ONModel3D.StatisticalMechanics.CenterKernel.Decomposition
public import ONModel3D.StatisticalMechanics.CenterKernel.Projection

/-! Factorization after inserting one standard Gaussian variable at the
cut. The same inner integral works for both exterior volumes,
center-kernel/latent.md, lines 11–36. -/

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

def innerTest (ρ : ProbabilityMeasure (SpinConfiguration N)) (β : ℝ) (D : Finset Site)
    (I : Finset LatticeBond) (z : Layer N I) (F : SpinConfiguration N → ℝ) : ℝ :=
  ∫ σ, F σ * gauss (signal I (inside D) β σ) z * freeWeight β D σ ∂ρ.toMeasure

theorem integral_evidence (hρ : IsGibbsState 0 ρ) (hβ : 0 ≤ β) (hd : D ⊆ U)
    (hi : bridges D U = I) (ω : SpinConfiguration N) (z : Layer N I)
    (F : SpinConfiguration N → ℝ) (hf : Continuous F) (hF : DependsOn F (D : Set Site)) :
    (∫ σ, F σ * gauss (total D I β σ) z ∂(volumeLaw β U 0 ω).toMeasure) =
      innerTest ρ β D I z F * evidence ρ β D U I z := by
  let X := signal (N := N) I (inside D) β
  let Y := signal (N := N) I (outside D) β
  let A : C(SpinConfiguration N,ℝ) :=
    ⟨fun σ => F σ * gauss (X σ) z * freeWeight β D σ,
      (hf.mul (continuous_gauss (continuous_signal _ _ _) continuous_const)).mul
        (continuous_freeWeight _ _)⟩
  let B : C(SpinConfiguration N,ℝ) :=
    ⟨fun σ => gauss (Y σ) z * freeWeight β (U \ D) σ,
      (continuous_gauss (continuous_signal _ _ _) continuous_const).mul
        (continuous_freeWeight _ _)⟩
  let G : C(SpinConfiguration N,ℝ) := ⟨fun σ => F σ * gauss (total D I β σ) z,
    hf.mul (continuous_gauss (continuous_total _ _ _) continuous_const)⟩
  have ha : DependsOn (⇑A) (D : Set Site) := by
    intro σ τ he
    simp only [A,X,ContinuousMap.coe_mk,hF he,depends_freeWeight β D he,depends_inner hi β he]
  have hb : DependsOn (⇑B) (↑(U \ D) : Set Site) := by
    intro σ τ he
    simp only [B,Y,ContinuousMap.coe_mk,depends_freeWeight β (U \ D) he,depends_outer hi β he]
  have hg : DependsOn (⇑G) (U : Set Site) := by
    intro σ τ he
    have h₁ := (Finset.coe_subset.mpr hd)
    have h₂ : (↑(U \ D) : Set Site) ⊆ U := Finset.coe_subset.mpr Finset.sdiff_subset
    simp only [G,ContinuousMap.coe_mk,total,hF.mono h₁ he,(depends_inner hi β).mono h₁ he,
      (depends_outer hi β).mono h₂ he]
  have he (σ) : G σ * freeWeight β U σ = A σ * B σ := by
    simp only [G,A,B,ContinuousMap.coe_mk,X,Y,total,free_signal hβ hd hi]
    rw [← mul_assoc,show F σ * gauss _ z * freeWeight β D σ * (gauss _ z * _) =
      F σ * (gauss (signal I (inside D) β σ) z * gauss (signal I (outside D) β σ) z) *
      (freeWeight β D σ * freeWeight β (U \ D) σ) from by ac_rfl,kernel_mul]
    ac_rfl
  have hl : Disjoint D (U \ D) :=
    Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx
  refine (integral_volume_of_reference hρ β U ω G hg).trans ?_
  simp_rw [he]
  rw [integral_independent hρ hl A B ha hb,mul_div_assoc]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
