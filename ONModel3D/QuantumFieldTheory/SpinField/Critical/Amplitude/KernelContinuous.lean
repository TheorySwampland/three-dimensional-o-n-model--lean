module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Kernel

/-! Joint continuity of the finite direction update on the whole
compact projection space, including its zero-radius fibres. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval

open Charge (Disc discRadius discRadius_nonneg continuous_discRadius spinProj joinSpin)
open Activation (Record pr continuous_pr)
open Sign (Assignment height)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {D Λ : Finset Site} {β : ℝ}

variable {F : SpinConfiguration N → ℝ}

theorem continuous_regenerate (h : i ≠ j) (β : ℝ) (D : Finset Site) (hf : Continuous F) :
    Continuous fun p : Record i j × SpinConfiguration N => regenerate h β D p.1 p.2 F := by
  let X := Record i j × SpinConfiguration N
  let Y := ↥D → Circle
  let m := XY.product (↥D)
  let η (q : X × Y) := Charge.joined (↥D) h (inside D q.1.1,q.2)
  have hU : Continuous fun q : X × Y => q.1.1 := continuous_fst.comp continuous_fst
  have hη₀ := (Charge.continuous_joined (↥D) h).comp
    (((continuous_inside i j D).comp hU).prodMk continuous_snd)
  have hη : Continuous η := hη₀
  have hτ : Continuous (fun q : X × Y => q.1.2) := continuous_snd.comp continuous_fst
  let w (p : X) (z : Y) := weight β D (fun x => (p.2 x).val) (η (p,z))
  let f (p : X) (z : Y) := F (fillRegion D p.2 (η (p,z)))
  have hw₀ := continuous_weight_param (continuous_const (y := β))
    (continuous_pi fun x : Site => continuous_subtypeVal.comp ((continuous_apply x).comp hτ)) hη
  have hw : Continuous w.uncurry := hw₀
  have hF₀ := hf.comp ((continuous_fillRegion D).comp (hτ.prodMk hη))
  have hF : Continuous f.uncurry := hF₀
  have hi (g : X → Y → ℝ) (hg : Continuous g.uncurry) :
      Continuous fun p => ∫ z, g p z ∂m := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := m) hg isCompact_univ
  exact (hi (fun p z => f p z * w p z) (hF.mul hw)).div (hi w hw) fun p =>
    (circleZ_pos h β p.2 (inside D p.1)).ne'

theorem continuous_regenerate_at (h : i ≠ j) (β : ℝ) (D : Finset Site)
    (U : Record i j) (hf : Continuous F) :
    Continuous (fun τ => regenerate h β D U τ F) := by
  have hc := (continuous_regenerate h β D hf).comp
    ((continuous_const (y := U)).prodMk (continuous_id (X := SpinConfiguration N)))
  exact hc

theorem continuous_regenerate_pr (h : i ≠ j) (β : ℝ) (D : Finset Site)
    (hf : Continuous F) :
    Continuous (fun τ => regenerate h β D (pr i j τ) τ F) := by
  have hc := (continuous_regenerate h β D hf).comp ((continuous_pr i j).prodMk continuous_id)
  exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
