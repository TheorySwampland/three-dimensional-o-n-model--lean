module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Invert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Source
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! Read the weighted cosine moment as a finite linear combination
of the radial images of the exterior windows used on the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin

open Critical MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction
open scoped InnerProductSpace
open Stress (magneticExtension)
open Stress.Multiple.Expansion.Window (Block kelvin kelvin_acts Valid inner_window)
open Stress.Shear.Net.Window (radial radial_eq)
open Stress.Insertion.Radial (state)
open Uniqueness.Rank.Radial Angular
open Dose.Neutral.Fourier (product cosine_test)

variable {n : ℕ} {g : Fin n → RealTest} {Δ : ℝ} {K : Kernel 2}

theorem massWindow_valid (Δ : ℝ) (hg : Valid g) : Valid (massWindow Δ ∘ g) := by
  refine ⟨fun i => ((kelvin_acts _).good ((kelvin_acts _).good (good hg i))).1,
    fun i y hy => hg.inside i y (massWindow_support _ (good hg i) hy),?_⟩
  intro i j hij
  exact (hg.disjoint hij).mono (massWindow_support Δ (good hg i))
    (massWindow_support Δ (good hg j))

theorem moment (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (v : Dose.Leg.Magnetic K Δ) (q : Fin n → Bool) (hg : Valid g) :
    (∫ z, Response.moment v q z * Response.tensor g z) =
      ∑ l : Spin.Color n, (product q l).re *
        ⟪v,radial K Δ ((⟨n,l,kelvin (Δ/2) ∘ g⟩ : Block).invert Δ)⟫_ℝ := by
  have hv := massWindow_valid Δ hg
  let F (l : Spin.Color n) (z : Config 2 n) :=
    (∏ i, massWindow Δ (g i) (z i)) * ⟪v,state (magneticExtension K) Δ l z⟫_ℝ
  have hi (l : Spin.Color n) : Integrable (F l) := by
    have h := (innerSL ℝ v).integrable_comp (Stress.Multiple.Expansion.Window.integrable hc l hv)
    simpa only [Function.comp_def,innerSL_apply_apply,real_inner_smul_right] using! h
  have he (l : Spin.Color n) :
      ⟪v,radial K Δ ((⟨n,l,kelvin (Δ/2) ∘ g⟩ : Block).invert Δ)⟫_ℝ = ∫ z, F l z := by
    rw [radial_eq hc ((exterior Δ l hg).valid Δ)]
    exact inner_window hc l hv v
  simp_rw [he,← integral_const_mul]
  rw [← integral_finsetSum _ (fun l _ => (hi l).const_mul _)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [Response.moment,Response.point,real_inner_smul_right,cosine_test,Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [F,massWindow_apply Δ (good hg _),Finset.prod_mul_distrib,Response.tensor]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin
end
