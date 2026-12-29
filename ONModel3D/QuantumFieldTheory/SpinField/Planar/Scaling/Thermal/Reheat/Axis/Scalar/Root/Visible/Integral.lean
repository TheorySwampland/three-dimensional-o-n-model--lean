module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Neighborhood
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Unit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Schwarz
import Mathlib.MeasureTheory.Integral.Prod

/-! Interchange the reflected pairing with integration over any
set of window configurations. The thermal measure on the row
does not change when the whole packet is translated. -/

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

open Stress.Multiple.Expansion.Window (Block)

variable {A : Block} {u : Spacing} {ε : ℝ}

open Plate.Lattice (continuous_reflect)

variable (d : Length.Band) {s : Spacing} (z' u : Spacing) (A : Block) {Z : Ω → ℝ}

private theorem joint (ha : (lens s).val ≤ 1) (hz : Continuous Z) :
    Integrable (fun p : Ω × Config 2 A.n =>
      integrand u s z' A p.2 p.1 * Z (p.1 ∘ θ)) ((XY.freeState d).toMeasure.prod volume) := by
  let μ := (XY.freeState d).toMeasure
  have hp : MeasurePreserving (shift (origin s)) μ μ :=
    (Length.input d).reflected.stationary (origin s)
  have hi := (hp.prod (MeasurePreserving.id (volume : Measure (Config 2 A.n)))).integrable_comp_of_integrable
    (Integral.tensor_integrable (XY.freeState d) ha A.l A.f)
  have hj : Integrable (fun p : Ω × Config 2 A.n => integrand u s z' A p.2 p.1) (μ.prod volume) :=
    hi.const_mul ((Real.sqrt 2 * (gain u z').val)^A.n)
  let f := (⟨Z,hz⟩ : C(Ω,ℝ))
  exact hj.mul_bdd ((hz.comp continuous_reflect).comp continuous_fst).aestronglyMeasurable
    (c := ‖f‖) (Eventually.of_forall fun p => ContinuousMap.norm_coe_le_norm f (p.1 ∘ θ))

theorem cross_integrable (ha : (lens s).val ≤ 1) (hz : Continuous Z) :
    Integrable (fun x => cross d (integrand u s z' A x) Z) :=
  (joint d z' u A ha hz).integral_prod_right

theorem cross_part (ha : (lens s).val ≤ 1) (hz : Continuous Z) (D : Set (Config 2 A.n)) :
    cross d (behind s (part (lens s) (gain u z') A D)) Z =
      ∫ x in D, cross d (integrand u s z' A x) Z := by
  let μ := (XY.freeState d).toMeasure
  have hi : Integrable (fun p : Ω × Config 2 A.n => integrand u s z' A p.2 p.1 * Z (p.1 ∘ θ))
      (μ.prod (volume.restrict D)) :=
    (joint d z' u A ha hz).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  calc
    _ = ∫ σ, ∫ x in D, integrand u s z' A x σ * Z (σ ∘ θ) ∂volume ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun σ => ?_
      dsimp only
      rw [integral_mul_const]
      simp only [integrand,integral_const_mul]
      rfl
    _ = _ := integral_integral_swap hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible
