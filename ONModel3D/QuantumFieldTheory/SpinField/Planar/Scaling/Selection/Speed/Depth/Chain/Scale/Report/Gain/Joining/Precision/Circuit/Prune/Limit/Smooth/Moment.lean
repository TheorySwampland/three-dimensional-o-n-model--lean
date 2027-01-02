module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Kernel.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Block
import Mathlib.Tactic.Ring

/-! Split the ordinary compact moment into a block of independent
smoothing windows and one fixed external block. The normalization of
each moving point is kept outside the external integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Smooth

open Critical Reference MeasureTheory Filter Stress Finset
open QFTInfra.Foundation (Config)
open Critical.Interaction (Kernel)
open Chain.Scale.Report.Gain.Joining
open Spherical (Data)
open Spherical.Cell (spin)
open Recovery.Layer.Match
open Multiple.Expansion.Window (Block)
open Shear.Net.Window (density mass)
open Letter.Period.Magnetic.Initial (smearing)
open scoped Classical

variable {μ : FieldLaw 2} {K : Kernel 2} {δ : ℝ} {ψ : RealTest} {Q : FieldLaw 2}
    {n : ℕ} {D : Fin n → ℝ} {b : Block}

theorem moment (s : Data μ K δ) (hψ : Pack.Probe Q ψ) (hb : b.compact)
    (c : Fin n → Fin 2) (x : Config 2 n) (r : Fin n → Spacing) (hD : ∀ i, 0 < D i) :
    Integrable (fun X => weightedKernel (smearing K b) δ c D X * weights δ ψ x r X) ∧
    (∫ ω, b.value ω * ∏ i, smooth ψ δ (D i) (x i) (r i) (c i) ω ∂μ.toMeasure) =
      ∫ X, weightedKernel (smearing K b) δ c D X * weights δ ψ x r X := by
  let f := windows δ ψ x r
  let a := (∏ j, (D j)^δ) * ∏ j, coefficient δ ψ (r j)
  obtain ⟨hi,he⟩ := Shear.Net.Window.moment s.products s.moments c
    (f := f) (windows_compact hψ δ x r) b.l (g := b.f) hb
  have hi' := hi
  rw [Measure.volume_eq_prod] at hi'
  have hu (X : Config 2 n) :
      (∫ y, density K c f b.l b.f (X,y)) = mass f X * smearing K b n c X := by
    unfold smearing
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y => by simp only [density]; ring)
  have hh : (fun X => weightedKernel (smearing K b) δ c D X * weights δ ψ x r X) =
      fun X => a * ∫ y, density K c f b.l b.f (X,y) := by
    funext X
    rw [hu]
    unfold weightedKernel weights a f
    ring
  rw [hh]
  refine ⟨hi'.integral_prod_left.const_mul a,?_⟩
  erw [integral_prod _ hi,Shear.Net.Law.color,Shear.Net.Law.color,
    Shear.Net.Law.inner_product,mixedMoment] at he
  rw [integral_const_mul,he,← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun ω => ?_
  simp only [smooth_apply ψ δ _ _ (hD _),prod_mul_distrib,a,spin,f,windows,
    Block.value,Block.tests,Fin.prod_univ_add,Fin.append_left,Fin.append_right]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Smooth
end
