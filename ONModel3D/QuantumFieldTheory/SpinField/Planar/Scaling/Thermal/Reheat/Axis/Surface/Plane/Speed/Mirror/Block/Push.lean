module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Block.Factor

/-! Moving a bounded reading by one finite gate preserves the
reflected norm after the appropriate input event has been imposed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Block

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open CenterPlane
open Stiffness.Markov (level lower upper mirror reindex)
open scoped ComplexConjugate ComplexInnerProductSpace

open Set
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Row pair area hit measurable_hit observed_hit continuous_pair entry decompose)
open Recovery.Plane.Sheet.Mirror (reflection reflection_read Gate gate alignedRows hit_union)
open Recovery.Plane.Sheet.Mirror.Time (Bounded readLp readLp_ae project bounded_memLp)
open Recovery.Plane.Sheet.Mirror.Block (Reading vector vector_ae measurable_read bound_read
  compress compress_ae read_memLp mask mask_bound norm_mask mirror_hit reflect_twice
  change_read seed seed_refine compress_seed)

variable (β : Band)
local notation "ρ" => (XY.freeState β)
local notation "μ" => ProbabilityMeasure.toMeasure (XY.freeState β)

variable {s t : Finset Bit}

variable {x y : Row s} (B : Gate x y)

def value (σ : Config) : ℂ :=
  (hit x).indicator (fun ω => ((factor β B) (reflection 0 0 ω) : ℂ)) σ

theorem value_measurable : Measurable[observed 2 (upper 0 0)] (value β B) := by
  have h : Measurable[observed 2 (lower 0 0)] (fun σ => ((factor β B) σ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_observed (continuous_factor β B).measurable (Surface.Bridge.sideFactor_depends β s B.rot))
  exact (reflection_read (j := 0) (m := 0) (b := true) h).indicator
    (observed_mono (Stiffness.Markov.level_subset_upper 0 0) _ (observed_hit x))

theorem value_bound : Bounded (value β B) := by
  obtain ⟨C,hC⟩ := (isCompact_range (continuous_factor β B)).isBounded.exists_norm_le
  apply mask_bound
  refine ⟨C,fun σ => ?_⟩
  rw [Complex.norm_real]
  exact hC _ ⟨_,rfl⟩

def push : Reading →ₗ[ℂ] Reading where
  toFun V := ⟨fun σ => value β B σ * V.val (B.change σ),
    (value_measurable β B).mul (change_read B V),
    (value_bound β B).mul ((bound_read V).comp B.change)⟩
  map_add' _ _ := Subtype.ext (funext fun _ => mul_add ..)
  map_smul' _ _ := Subtype.ext (funext fun _ => mul_left_comm ..)

theorem compress_norm (V : Reading) :
    (‖compress ρ V‖^2 : ℝ) =
      (∫ σ, V.val σ * conj (V.val (reflection 0 0 σ)) ∂μ).re := by
  rw [reflected_square β (b := false) (j := 0) (m := 0) (read_memLp ρ V) (measurable_read V),
    Complex.ofReal_re]
  change ‖(compress ρ V).val‖^2 = _
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def,← integral_re]
  · refine integral_congr_ae ?_
    filter_upwards [compress_ae ρ V] with σ hσ
    rw [hσ,inner_self_eq_norm_sq]
  · exact L2.integrable_inner _ _

/-- In the reflected time pairing the two half-weights combine to the
full change of Gibbs weight. The prescribed input event is transported
by the same finite family of rotations. -/
theorem reflected_push (V : Reading) (σ : Config) :
    (push β B V).val σ * conj ((push β B V).val (reflection 0 0 σ)) =
      (pair (factor β B) σ : ℂ) * ((mask y V).val (B.change σ) *
        conj ((mask y V).val (reflection 0 0 (B.change σ)))) := by
  change value β B σ * V.val (B.change σ) *
    conj (value β B (reflection 0 0 σ) * V.val (B.change (reflection 0 0 σ))) =
      _ * ((hit y).indicator V.val (B.change σ) *
        conj ((hit y).indicator V.val (reflection 0 0 (B.change σ))))
  by_cases h : σ ∈ hit x
  · rw [value,value,indicator_of_mem h,indicator_of_mem ((mirror_hit _ _).mpr h),
      indicator_of_mem ((B.hit_change σ).mpr h),
      indicator_of_mem ((mirror_hit _ _).mpr ((B.hit_change σ).mpr h)),
      reflect_twice,B.reflect_change,map_mul,Complex.conj_ofReal]
    rw [pair,Complex.ofReal_mul]
    exact mul_mul_mul_comm _ _ _ _
  rw [value,indicator_of_notMem h,zero_mul,zero_mul,
    indicator_of_notMem (mt (B.hit_change σ).mp h),zero_mul,mul_zero]

theorem norm_push_eq (V : Reading) :
    ‖compress ρ (push β B V)‖ = ‖compress ρ (mask y V)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [compress_norm β,compress_norm β]
  have hm : Measurable (mask y V).val :=
    (measurable_read _).mono (observed_le 2 _) le_rfl
  have ht := tilt β B (hm.mul (Complex.continuous_conj.measurable.comp
    (hm.comp (reflection_preserving β 0 0).measurable)))
  exact congrArg Complex.re ((integral_congr_ae (.of_forall (reflected_push β B V))).trans ht)

theorem norm_push (V : Reading) :
    ‖compress ρ (push β B V)‖ ≤ ‖compress ρ V‖ :=
  (norm_push_eq β B V).le.trans (norm_mask ρ y V)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Block
end
