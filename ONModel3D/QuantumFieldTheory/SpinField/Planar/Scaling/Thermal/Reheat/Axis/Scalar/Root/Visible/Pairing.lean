module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Gram
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Schwarz
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Compute errors in the reflected square by testing the
difference against every negative-time observation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation StatisticalMechanics PhaseDiagram
open Critical.Rotation (chart_injective mirrorPair)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Stress (position)
open NonGaussian.Harmonic.Pair (axisPoint)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open Plate.Lattice (negative square polynomial)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
local notation "θ" => axisReflection 0 0

variable {S : LatticeFamily} {Q : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}

open Plate.Lattice (continuous_reflect reflect_involutive schwarz_form)

variable (d : Length.Band) {U V Z : Ω → ℝ}

theorem cross_add (hu : Continuous U) (hv : Continuous V) (hz : Continuous Z) :
    cross d (U+V) Z = cross d U Z + cross d V Z := by
  have hi (W : Ω → ℝ) (hw : Continuous W) :
      Integrable (fun σ => W σ * Z (σ ∘ θ)) (XY.freeState d).toMeasure :=
    (hw.mul (hz.comp continuous_reflect)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [cross,Pi.add_apply,add_mul,integral_add (hi U hu) (hi V hv)]

theorem cross_sub (hu : Continuous U) (hv : Continuous V) (hz : Continuous Z) :
    cross d (U-V) Z = cross d U Z - cross d V Z := by
  have hh := cross_add d hu hv.neg hz
  simpa only [sub_eq_add_neg,cross,Pi.neg_apply,neg_mul,integral_neg] using hh

theorem cross_left (U Z : Ω → ℝ) (s : ℝ) :
    cross d (s • U) Z = s * cross d U Z := by
  simpa only [one_smul,mul_one] using cross_smul d s 1 U Z

theorem cross_schwarz (hu : negative U) (hz : negative Z) :
    |cross d U Z|^2 ≤ square d U * square d Z := by
  obtain ⟨hc,T,hT,hU⟩ := hu
  obtain ⟨hj,A,hA,hZ⟩ := hz
  have hp (x) (hx : x ∈ A.image θ) : 0 < x 0 := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    simpa [axisReflection] using hA y hy
  have hs : DependsOn (fun σ : Ω => Z (σ ∘ θ)) (A.image θ : Set Site) :=
    fun _ _ he => hZ fun i hi => he _ (Finset.mem_image_of_mem θ hi)
  have h := schwarz_form d (W := U) (Z := fun σ => Z (σ ∘ θ))
    hT hp hc (hj.comp continuous_reflect) hU hs
  have he (σ : Ω) : (σ ∘ θ) ∘ θ = σ := reflect_involutive σ
  simpa only [he,cross,square] using h

theorem cross_error {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : negative U) (hz : negative Z) (he : square d U ≤ δ^2) :
    |cross d U Z| ≤ δ * Real.sqrt (square d Z) := by
  have h := hz.square_nonneg d
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt h]
  exact (cross_schwarz d hu hz).trans (mul_le_mul_of_nonneg_right he h)

theorem dual_error {δ : ℝ} (hu : negative U)
    (he : ∀ Z : Ω → ℝ, negative Z → |cross d U Z| ≤ δ * Real.sqrt (square d Z)) :
    square d U ≤ δ^2 := by
  have h := hu.square_nonneg d
  have hb : |square d U| ≤ δ * Real.sqrt (square d U) := he _ hu
  rw [abs_of_nonneg h] at hb
  nlinarith only [hb,Real.sq_sqrt h,sq_nonneg (δ - Real.sqrt (square d U))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible
