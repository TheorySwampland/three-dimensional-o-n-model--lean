module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Slice

/-! The normalized four rows use the zeroth order marginal and
joint masses. Their determinant carries the same inverse mass as
the trial. In the exact rows the residual is the normalized
conditional prediction error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Finset Reference
open Meet.Erase (inputs rows)
open UniqueCFT.Report (Law)
open Signal (Mark)
open Profile (Panel)
open scoped Classical

variable {A : Type} [Fintype A] {b : ℕ} (K : Channel b A)
    (Y : Signal.Mark → ℕ × Finset Site) (m : Fin 2 → A → ℝ)
    (w : List Signal.Mark)
variable (u : Finset (Index w)) (i : Index w)

local notation "V" => sites K Y w

open PowerSeries
open Density (mass)
open WordJet (Direction testNorm test_scale)
variable [MeasurableSpace A] (q : Letters A)
    (U : ((↥(sites K Y w) → A) → ℝ) → Direction)
local notation "M₁" => mass (singleDraw K Y w i) q
local notation "M₂" => mass (joint K Y w) q

def four (o : Record Y w A) : Four :=
  let g := outside K Y m w (insert i u) o
  ⟨C (M₁ (o i))⁻¹ * U (fun x => margin K Y w o i x * marker K Y m w i x),
   C (M₂ o)⁻¹ * U g, C (M₁ (o i))⁻¹ * U (margin K Y w o i),
   C (M₂ o)⁻¹ * U (fun x => marker K Y m w i x * g x)⟩

theorem four_det (o : Record Y w A) :
    (four K Y m w u i q U o).det = C (M₂ o)⁻¹ * divided K Y m w u i q U o := by
  dsimp only [four,Four.det,divided,defect]
  ring

private theorem residual_aux (a g z h : Direction) (r s : ℝ)
    (hz : constantCoeff z ≠ 0) (hr : r ≠ 0) :
    Four.residual ⟨C r * a,C s * g,C r * z,C s * h⟩ = C s * (z⁻¹ * a * g - h) := by
  have hy : constantCoeff (C r * z) ≠ 0 := by
    rw [map_mul,constantCoeff_C]
    exact mul_ne_zero hr hz
  have he : (C r * z)⁻¹ * C r = z⁻¹ := by
    apply (PowerSeries.eq_inv_iff_mul_eq_one hz).mpr
    rw [mul_assoc]
    exact PowerSeries.inv_mul_cancel _ hy
  dsimp only [Four.residual,Four.det]
  rw [mul_sub,← mul_assoc _ (C r*z),PowerSeries.inv_mul_cancel _ hy,one_mul,
    ← mul_assoc,← mul_assoc _ (C r) a,he]
  ring

variable {ι : Type} (ρ : MvPowerSeries ι ℝ →+* Direction)
    (p : Letter.Pattern A → MvPowerSeries ι ℝ)

theorem four_residual (o : Record Y w A) (hz : constantCoeff (read ρ p V
    (margin K Y w o i)) ≠ 0) (h₁ : M₁ (o i) ≠ 0) :
    (four K Y m w u i q (read ρ p V) o).residual =
      C (M₂ o)⁻¹ * error K Y m w ρ p u i o :=
  residual_aux _ _ _ _ _ _ hz (inv_ne_zero h₁)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
