module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Project
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Control
import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Quartic

/-! Conditional Gibbs averaging is linear and contracts the fourth
moment under the free law at the same temperature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Construction.Mesh.Grid (sq_average_le)

local notation "Ω" => SpinConfiguration 2

theorem project_lp (d : Length.Band) (D : Finset Site) {W : Ω → ℝ} (hw : Continuous W) :
    lpNorm (Contact.project d D W) 4 (XY.freeState d).toMeasure ≤
      lpNorm W 4 (XY.freeState d).toMeasure := by
  let ν := (XY.freeState d).toMeasure
  have hc := Contact.project_continuous d D hw
  have h₂ : Continuous (fun σ => W σ^2) := hw.pow 2
  have h₄ : Continuous (fun σ => W σ^4) := hw.pow 4
  have hi : Integrable (fun σ => W σ^4) ν :=
    h₄.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg := XY.freeState_gibbs d
  change lpNorm (Contact.project d D W) 4 ν ≤ lpNorm W 4 ν
  refine le_of_pow_le_pow_left₀ (n := 4) (by decide) lpNorm_nonneg ?_
  rw [Cylinder.Blocks.fourth ν hc,Cylinder.Blocks.fourth ν hw]
  calc
    _ ≤ ∫ σ, Contact.project d D (fun τ => W τ^4) σ ∂ν := by
      refine integral_mono ((hc.pow 4).integrable_of_hasCompactSupport (.of_compactSpace _))
        (integrable_update_of_gibbs hg D hi) fun σ => ?_
      let ρ := (updateLaw d D σ).toMeasure
      have h₁' : Integrable W ρ := hw.integrable_of_hasCompactSupport (.of_compactSpace _)
      have h₂' : Integrable (fun τ => W τ^2) ρ :=
        h₂.integrable_of_hasCompactSupport (.of_compactSpace _)
      have h₄' : Integrable (fun τ => (W τ^2)^2) ρ :=
        (h₂.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
      have ha := pow_le_pow_left₀ (sq_nonneg _) (sq_average_le h₁' h₂') 2
      have hb := sq_average_le h₂' h₄'
      simpa only [Contact.project,← pow_mul,show (2:ℕ)*2 = 4 from rfl] using ha.trans hb
    _ = _ := (integral_update_of_gibbs hg D hi).symm

theorem project_sub (d : Length.Band) (D : Finset Site) {X Y : Ω → ℝ}
    (hx : Continuous X) (hy : Continuous Y) :
    Contact.project d D (X-Y) = Contact.project d D X - Contact.project d D Y := by
  funext σ
  let ρ := (updateLaw d D σ).toMeasure
  have hX : Integrable X ρ := hx.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hY : Integrable Y ρ := hy.integrable_of_hasCompactSupport (.of_compactSpace _)
  exact integral_sub hX hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian
