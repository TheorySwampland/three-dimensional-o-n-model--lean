module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time

/-! A bounded insertion at the first two time layers acts on the
conditional projection of every future reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Time

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open CenterPlane
open Stiffness.Markov (level lower upper mirror reindex)
open scoped ComplexConjugate ComplexInnerProductSpace

open Recovery.Plane (face face_le)
open Recovery.Plane.Sheet.Mirror.Time (Bounded bounded_memLp readLp readLp_ae project
  translate translate_read translate_upper translate_lower project_inner project_ext
  project_test project_one readLp_inner future_at_zero read_future_after)

variable (β : Band)
local notation "ρ" => (XY.freeState β)
local notation "μ" => ProbabilityMeasure.toMeasure (XY.freeState β)

def Inserts
    (Z : Config → ℂ) (T : Whole β →L[ℂ] Whole β) : Prop :=
  ∀ (U V : Config → ℂ) (hU : Measurable[observed 2 (lower 0 0)] U)
    (hV : Measurable[observed 2 (upper 0 1)] V) (bU : Bounded U) (bV : Bounded V),
    (∫ σ, star (U σ) * Z σ * V σ ∂μ) =
      ⟪project (readLp ρ U hU bU),T (project (readLp ρ V hV bV))⟫

structure Block
    (T : Whole β →L[ℂ] Whole β) where
  value : Config → ℂ
  measurable : Measurable[observed 2 (upper 0 0 ∩ lower 0 1)] value
  bounded : Bounded value
  inserts : Inserts β value T

theorem forward_step_pow (m : ℕ) :
    forward β ^ (2*m) = step β ^ m := by rw [pow_mul,pow_two,step]

variable {β} {T : Whole β →L[ℂ] Whole β}

theorem Block.future (Z : Block β T) : Measurable[observed 2 (upper 0 0)] Z.value :=
  Z.measurable.mono (observed_mono Set.inter_subset_left) le_rfl

theorem Block.apply_project (Z : Block β T) (V : Config → ℂ)
    (hV : Measurable[observed 2 (upper 0 1)] V) (hb : Bounded V) :
    project (readLp ρ (fun σ => Z.value σ * V σ) (Z.future.mul (future_at_zero hV))
      (Z.bounded.mul hb)) = T (project (readLp ρ V hV hb)) := by
  apply project_ext ρ
  intro U hU bU
  have hU' : Measurable[observed 2 (lower 0 0)] U := hU.mono (observed_mono (fun x hx =>
    le_of_eq (show x 0 = 0 from hx))) le_rfl
  rw [project_inner,project_test ρ U hU bU,readLp_inner]
  have he : readLp ρ U hU' bU = readLp ρ U hU bU :=
    Lp.ext ((readLp_ae ρ U hU' bU).trans (readLp_ae ρ U hU bU).symm)
  simpa only [mul_assoc,he] using Z.inserts U V hU' hV bU hb


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Time
end
